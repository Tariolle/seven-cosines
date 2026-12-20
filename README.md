# Seven cosines on a line (Palomar package)

This branch packages the Lean proof that at most seven points of $C\times C$, with $C=\{\cos(2\pi r)\mid r\in\mathbb Q\}$, lie on a line $y=a+bx$ with $ab\ne0$, as one Lake project for Lean v4.36.0 and Mathlib v4.36.0. It is laid out for submission to the [Palomar registry](https://palomar-registry.org/how-to-submit).

The original Lean 4.34.1 development and its documentation live on `main`, at commit [`4318133`](https://github.com/Tariolle/seven-cosines/tree/4318133b1da450da055b3fa40364ef3db21d1ccb), archived at [doi:10.5281/zenodo.25456712](https://doi.org/10.5281/zenodo.25456712).

## Compared statements

[`Challenge.lean`](Challenge.lean) states four theorems in Mathlib terms only, and [`Solution.lean`](Solution.lean) proves them. Write $\varphi=(1+\sqrt5)/2$. For $ab\ne0$ the line $y=a+bx$ has intercepts $a$ and $-a/b$.

| Declaration | Statement |
| --- | --- |
| `SevenCosines.affine_cosines` | At most 7 points of $C\times C$ lie on $y=a+bx$. Exactly 7 lie on it if and only if $\{2\lvert a\rvert,2\lvert a/b\rvert\}$ is $\{1,\varphi\}$ or $\{1,\varphi^{-1}\}$. |
| `SevenCosines.extremal_lines` | Exactly 16 pairs $(a,b)$ with $ab\ne0$ give a line containing 7 points. |
| `SevenCosines.roots_of_unity` | At most 26 ordered pairs $(z,w)$ of complex roots of unity satisfy $w+w^{-1}=2a+b(z+z^{-1})$, with equality under the same criterion. |
| `SevenCosines.other_pairs` | Outside that criterion there are at most 24 such pairs. |

Cardinalities are `Set.encard` in `ℕ∞`, so the bounds also rule out infinite sets. The hypothesis $ab\ne0$ is needed: $y=x$ and $y=0$ contain infinitely many points of $C\times C$.

`affine_cosines` and `roots_of_unity` are the theorems `Sept.affine_cosines` and `Sept.roots_of_unity` of `main`, word for word. `extremal_lines` and `other_pairs` restate `Sept.extremal_lines` and `Sept.other_pairs` with the project definitions `solutions`, `pairs` and `Special` unfolded. Each Solution proof applies the corresponding `Sept` theorem. `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]` for all four. The only `sorry`s are those Comparator expects in `Challenge.lean`; there is no `native_decide` and no custom axiom.

## Layout

| Path | Content |
| --- | --- |
| `Challenge.lean` | The four statements, proved by `sorry`, for Comparator |
| `Solution.lean` | The same statements, proved from `Sept` |
| `Sept.lean`, `Sept/` | The proof: 48 modules, including nine generated certificate files |
| `docs/proof.md` | Informal account of the proof formalized in `Sept/` |
| `docs/spectrum.md` | Paper-only application to weighted discrete tori, not formalized |
| `scripts/` | Certificate generators and optional numerical checks |
| `comparator.json`, `formalization.yaml` | Palomar configuration and metadata |

## Argument

The [proof](docs/proof.md) writes each coordinate as $(\omega+\omega^{-1})/2$ for a root of unity $\omega$ and first separates the powers of two in the orders. It then reduces the coordinates modulo a prime above 2 in a cyclotomic field. Two successive applications of a Frobenius difference operator force any seven points to contain both intercepts and determine their possible orders. Sections 6 and 7 of the proof, with one or two T axes, rest on 27 polynomial certificates over the field with two elements. `scripts/generate.py` writes them to `Sept/HTCheck.lean` and `Sept/TTCheck0.lean` to `Sept/TTCheck3.lean`, where Lean checks them with `decide +kernel`, and `scripts/bridge.py` writes `Sept/Solve0.lean` to `Sept/Solve3.lean`, which connect them to the hypotheses of the proof.

## Build and check

On Linux, macOS, Windows or WSL2 with [elan](https://github.com/leanprover/elan):

```sh
lake exe cache get
lake build Challenge Solution
python3 scripts/check_generation.py
```

The build prints the axiom report of each compared declaration. `check_generation.py` regenerates the nine certificate files in a temporary directory and compares them with the committed sources; it needs only the Python standard library.

For the Comparator preflight, install [bubblewrap](https://github.com/containers/bubblewrap) on Linux and run `./verify-linux.sh`. Like the Palomar template's `scripts/verify-comparator.sh`, it runs `lake comparator` with the Lean kernel and the nanoda and con-ron kernels bundled with the toolchain.

## Port from `main`

- `lean-toolchain` and the Mathlib pin move from Lean 4.34.1 to v4.36.0.
- Every source file uses the module system: a `module` header, `public import`s and `@[expose] public section`. The generators emit the same headers.
- `Sept/Descent.lean` names its strong-induction alternative `ind` instead of `h`, as the new Mathlib requires.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `NOTICE` and `verify-linux.sh` are new.

No statement or other proof changed.

## Pins

- Lean `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); every dependency is pinned to a commit in `lake-manifest.json`

## Sources and novelty

Florent Tariolle posed the question. A targeted literature search in December 2026 found no earlier statement of it, of the bound 7 or of the bound 26; novelty has not been established by a systematic search. Related work, none of it used in the proof:

- Conway and Jones, [Trigonometric diophantine equations](http://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3033.pdf), Acta Arith. 30 (1976), classify small rational relations between cosines of rational angles.
- Beukers and Smyth, [Cyclotomic points on curves](https://dspace.library.uu.nl/handle/1874/1618) (2002), bound the points with root-of-unity coordinates on a plane curve $f=0$ by $22V(f)$, which is 44 for the curves above. The bound 26 is sharp for this family.
- Xue, [On structured cosine sums and applications](https://arxiv.org/abs/2607.20907), Theorem A, shows that a nonzero real number has at most three representations $\cos\alpha+\cos\beta$ with rational angles, which concerns the lines of slope $-1$.
- Xie, Zhao and Zhao, [On the multiplicity of the eigenvalues of discrete tori](https://arxiv.org/abs/2411.18874), prove the optimal bound 24 on square tori. `docs/spectrum.md` derives the weighted analogue 26 from `roots_of_unity` on paper.

## Licence

Released under Apache-2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). Lake dependencies keep their own licences.

## AI use

Florent Tariolle posed the question and directed the project. GPT-6.3 Astra agents, in OpenAI ChatGPT and Codex, found the proof, formalized it in Lean 4.34.1 and wrote the exposition. Claude Opus 5.5, in Claude Code, ported the project to Lean v4.36.0 and the module system, wrote the Challenge and Solution files and the Palomar metadata, and searched the literature. See `formalization.yaml` for details.
