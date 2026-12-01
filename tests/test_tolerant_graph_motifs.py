from microassert.pipeline.semantic_slicing import build_verification_regions
from microassert.rtl_frontend.graph_patterns import detect_graph_patterns
from microassert.rtl_frontend.hierarchical_design import build_hierarchical_design_map
from microassert.rtl_frontend.parser import parse_rtl
from microassert.rtl_frontend.semantic_graph import build_semantic_graph


def test_guard_path_recovers_split_rtl_and_retains_semantic_checks(tmp_path):
    rtl = tmp_path / "guards.sv"
    rtl.write_text("""
module split_decode(input clk, en, input [6:0] op, output reg decoded);
    wire hit;
    assign hit = (op == 7'h33);
    always @(posedge clk) begin
        decoded <= 0;
        if (en && hit) decoded <= 1;
    end
endmodule
module registered_guard(input clk, en, input [6:0] op, output reg decoded);
    reg hit;
    always @(posedge clk) hit <= (op == 7'h33);
    always @(posedge clk) begin
        decoded <= 0;
        if (en && hit) decoded <= 1;
    end
endmodule
module split_fsm(input clk, start, done, output reg active);
    wire complete;
    assign complete = active && done;
    always @(posedge clk) begin
        if (start) active <= 1;
        else if (complete) active <= 0;
    end
endmodule
module mixed_clock(input clk, start, done, output reg active);
    wire complete;
    assign complete = active && done;
    always @(posedge clk) if (start) active <= 1;
    always @(negedge clk) if (complete) active <= 0;
endmodule
""")
    design = parse_rtl([rtl])
    graph = build_semantic_graph(design)
    exact = detect_graph_patterns(graph, matching_backend="attributed_vf2")
    tolerant = detect_graph_patterns(graph)
    original = {p["candidate_id"] for p in exact["patterns"]}
    assert original <= {p["candidate_id"] for p in tolerant["patterns"]}
    added = [p for p in tolerant["patterns"] if p["candidate_id"] not in original]
    assert {(p["module"], p["kind"], p["anchor_signals"][0]) for p in added} == {
        ("split_decode", "DECODE", "decoded"), ("split_fsm", "FSM", "active"),
    }
    for p in added:
        cert = p["match_certificate"]
        path = cert["guard_path"]["edges"]
        assert cert["edit_cost"] == 1
        assert [edge["type"] for edge in path] == ["DATA", "DATA", "CONTROL"]
        assert all(edge in graph["edges"] for edge in path)
        assert all(edge["target"] in p["core_node_ids"] for edge in path)


def test_masked_decode_requires_evidence_for_every_disjunct(tmp_path):
    rtl = tmp_path / "masked.sv"
    rtl.write_text("""
module masked(input [6:0] op, input en, gate, output ok, bad_or, bad_mask, bad_value);
    assign ok = en && (((op & 7'h7f) == 7'h33) || ((op & 7'h0f) == 7'h03));
    assign bad_or = ((op & 7'h7f) == 7'h33) || (en && gate);
    assign bad_mask = ((op & 7'h00) == 7'h00);
    assign bad_value = ((op & 7'h0f) == 7'h33);
endmodule
""")
    design = parse_rtl([rtl])
    graph = build_semantic_graph(design)
    exact = detect_graph_patterns(graph, matching_backend="attributed_vf2")["patterns"]
    assert not any(p["kind"] == "DECODE" for p in exact)
    tolerant = detect_graph_patterns(graph, matching_backend="tolerant_vf2")["patterns"]
    decode = [p for p in tolerant if p["kind"] == "DECODE"]
    assert [p["anchor_signals"] for p in decode] == [["ok"]]
    cert = decode[0]["match_certificate"]
    assert cert["edit_cost"] == 1
    assert cert["masked_decode"]["mask_value_pairs"] == [{"mask": 127, "value": 51}, {"mask": 15, "value": 3}]
    hierarchy = build_hierarchical_design_map(design, graph, "masked")
    regions = build_verification_regions(design, graph, hierarchy)
    region = next(r for r in regions["regions"] if r["kind"] == "DECODE")
    assert region["seed_signals"] == ["ok"]
    assert region["match_certificate"] == cert
    exact_regions = build_verification_regions(design, graph, hierarchy, matching_backend="attributed_vf2")
    assert not any(r["kind"] == "DECODE" for r in exact_regions["regions"])
