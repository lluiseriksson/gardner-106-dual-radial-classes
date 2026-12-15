# Dual Schneider-Schuster Density Theorems for $L_p$-Radial Classes (Gardner AIM 2007 Problem 1.06)

**Author:** Lluis Eriksson
**License:** MIT

This repository contains the complete manuscript and multi-layer verification suite resolving Problem 1.06 of Richard J. Gardner from the 2007 AIM Problem List (*Fourier Analytic Methods in Convex Geometry*), dualizing the Schneider-Schuster (2007) density theorem for rotation-invariant Minkowski classes to $L_p$-radial classes, intersection-body radial classes, and positive-measure affine ellipsoid rigidity across all dimensions $n \ge 2$ and all $p \in \mathbb{R} \setminus \{0\}$.

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`: Complete self-contained manuscript proving Theorems 1 through 5.
- `verify/verify_zero_float.py`: Exact zero-float rational certification suite with automated AST purity gate `(0, 0, 0)` (918 Gegenbauer ladder checks, 8 ellipsoid affine polynomial checks, 8 Newton-Hankel/Cramer/Waring checks, 117 spherical Radon eigenvalue checks, and 5 exact witness checks).
- `verify/hp_check.py`: 50-digit `mpmath` multiprecision verification of spherical Jacobians, complex-step Lie derivatives, and affine/centroid obstruction contrasts.
- `tests/test_adversarial.py`: `pytest -W error` test suite including adversarial mutation controls.
- `lean/Gardner106.lean`, `lean/AuditAxioms.lean`: Pure `Init`-only Lean 4.36.0 formalization of 28 theorems compiled with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, and zero `Classical.choice` (axioms subset of `{propext, Quot.sound}`).

## Reproducing All Checks

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v tests/test_adversarial.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
