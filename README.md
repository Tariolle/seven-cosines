# Seven cosines on a line

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25456712.svg)](https://doi.org/10.5281/zenodo.25456712)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000158.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000158)

Let $C = \{\cos(2\pi r) \mid r \in \mathbb{Q}\}$. How many points of $C \times C$ can lie on a line $y=a+bx$ with $a,b\in\mathbb R$ and $ab\ne 0$?

**At most seven.** Exactly **16 lines** attain this bound. Write $\varphi=(1+\sqrt{5})/2$. A line attains seven if and only if the absolute values of its two axis intercepts form one of these pairs, in either order.

$$
\left(\frac12,\frac{\varphi}{2}\right)
\quad\text{or}\quad
\left(\frac12,\frac{1}{2\varphi}\right).
$$

For example, set $c_i=\cos(2\pi i/60)$. The seven points $(c_i,c_j)$ on $y=\varphi(x-1/2)$ are given by

| $i$ | 0 | 4 | 6 | 10 | 12 | 15 | 16 |
|---|---|---|---|---|---|---|---|
| $j$ | 6 | 8 | 10 | 15 | 18 | 24 | 28 |

Both restrictions matter. The lines $y=x$ and $y=0$ each contain infinitely many points of $C\times C$.

## Results

| Result | Where to find it |
|---|---|
| Sharp bound and equality criterion for arbitrary rational angles | [`Sept.affine_cosines`](Sept.lean) |
| The 16 lines and their parametrization | [`Sept.extremal_lines`](Sept/Main.lean) · [`Sept.line`](Sept/Count.lean) |
| At most 26 ordered pairs of roots of unity solving $z+z^{-1}=2a+b(w+w^{-1})$, at most 24 off the 16 lines | [`Sept.roots_of_unity`](Sept.lean) · [`Sept.other_pairs`](Sept/Main.lean) |

The [proof](docs/proof.md) reduces the coordinates modulo a prime above 2. Two successive applications of a Frobenius difference operator force any seven points to include both intercepts and determine their possible orders.

A [spectral application](docs/spectrum.md) gives the sharp multiplicity bound 26 for nonzero adjacency eigenvalues of weighted rectangular tori. This corollary has a separate mathematical proof here. Lean verifies the arithmetic results in the table.

## Verify with Lean

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
lake exe cache get
lake build Sept
lake env lean Sept.lean
```

The project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lake-manifest.json). The last command prints the axioms of the main results. Expect only `propext`, `Classical.choice` and `Quot.sound`. To use the theorems in Lean, `import Sept`.

The [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000158) independently checked the four main theorems with the Lean kernel, `nanoda` and `con-ron`. It used the [self-contained Lean 4.36.0 package at `7ba9154`](https://github.com/Tariolle/seven-cosines/tree/7ba9154a5673430405e4ef2f1f81f580a3449c5e), a port of the proof on `main`.

Lean checks the certificates directly. The [optional Python scripts](scripts/README.md) reproduce them and check the examples.

## License

Released under [Apache 2.0](LICENSE).
