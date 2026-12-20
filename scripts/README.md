# Optional checks

Run these commands from the repository root with Python 3.10 or later. The Lean build uses the checked-in certificates and runs independently of Python.

```sh
python scripts/check_generation.py
```

This uses only the standard library. It regenerates nine files in a temporary directory, compares them with the Lean sources and reports `27 cases, 79 targets`. [certificate.py](certificate.py) constructs the polynomial systems from the [proof](../docs/proof.md). [generate.py](generate.py) performs elimination over the two-element field and records witnesses. [bridge.py](bridge.py) connects the TT witnesses to the hypotheses in Lean. The [Lean checker](../Sept/Checker.lean) proves that each certificate implies its target.

For the symbolic and spectral checks, install SymPy in your Python environment.

```sh
python -m pip install sympy==1.14.0
python scripts/check_identities.py
python scripts/check_spectral.py
```

The first script verifies polynomial identities and the seven-point example. The second counts the 3,600 Fourier modes on the order-60 square torus using exact cyclotomic arithmetic. It checks all eight weighted equality cases and the equal-weight maximum of 24.
