# Running validation

Install the development dependencies and run the offline test suite.

```bash
python -m pip install -e '.[dev,audit]'
python -m pytest
```

The tests use small RTL fixtures and mock the LLM and JasperGold calls used by
the orchestration tests. They cover graph matching, contract grounding, SVA
generation and the measurement parsers.

Use the included controller to try structural analysis:

```bash
microassert analyze --config configs/example.yaml --output outputs/controller
```

For a formal run, configure JasperGold according to [the configuration
reference](configuration.md) and use a separate output directory:

```bash
microassert formal --config configs/example.yaml \
  --properties outputs/controller/properties.json --output outputs/controller_formal
```
