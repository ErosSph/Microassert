# Microassert

An evidence-linked research framework for RTL graph matching, local contracts,
cross-region SVA composition, and formal-feedback-driven refinement.


## Environment Setup

```bash
cd Microassert
python3 -m venv .venv
source .venv/bin/activate
python -m pip install --upgrade pip
python -m pip install -e '.[dev,audit]'
python -m pytest
microassert --help
```

## Configure LLM

```bash
export LLM_BASE_URL='https://your-provider.example/v1'
export LLM_MODEL='your-enabled-model'
read -rs -p 'LLM API key: ' LLM_API_KEY; echo
export LLM_API_KEY
microassert check-llm --config configs/example.yaml
```
