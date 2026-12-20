module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card

public section

/-!
# Seven cosines on a line

Let `C = {cos(2πr) | r ∈ ℚ}`. A point `(x, y)` of `C × C` lies on the line
`y = a + b x` exactly when `x ∈ C` and `a + b x ∈ C`, so the points of `C × C`
on that line correspond to the set `S` of their first coordinates below.
Cardinalities are `Set.encard`, valued in `ℕ∞`, so an infinite set has
cardinality `⊤` and the bounds exclude it. Throughout, `φ = (1 + √5)/2`.

For `a b ≠ 0`, the line `y = a + b x` meets the `y`-axis at `a` and the
`x`-axis at `-a/b`. The equality criterion says that the absolute values of
these two intercepts, doubled, are `{1, φ}` or `{1, φ⁻¹}`.

The same lines govern ordered pairs `(z, w)` of complex roots of unity with
`w + w⁻¹ = 2a + b (z + z⁻¹)`.
-/

namespace SevenCosines

/-- **Sharp bound.** For `a b ≠ 0`, at most seven points of `C × C` lie on
`y = a + b x`, and exactly seven lie on it if and only if the doubled absolute
values of the intercepts `a` and `-a/b` form the set `{1, φ}` or `{1, φ⁻¹}`. -/
theorem affine_cosines (a b : ℝ) (hab : a*b ≠ 0) :
    let S := {x : ℝ | (∃ r : ℚ, x = Real.cos (2 * Real.pi * r)) ∧
                        ∃ r : ℚ, a+b*x = Real.cos (2 * Real.pi * r)}
    let φ := (1 + Real.sqrt 5)/2
    S.encard ≤ 7 ∧
      (S.encard = 7 ↔ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨
                       ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) := by
  sorry

/-- **The sixteen lines.** Exactly sixteen pairs `(a, b)` with `a b ≠ 0` give a
line `y = a + b x` containing seven points of `C × C`. -/
theorem extremal_lines :
    {p : ℝ × ℝ | p.1*p.2 ≠ 0 ∧
      {x : ℝ | (∃ r : ℚ, x = Real.cos (2 * Real.pi * r)) ∧
               ∃ r : ℚ, p.1+p.2*x = Real.cos (2 * Real.pi * r)}.encard = 7}.encard = 16 := by
  sorry

/-- **Roots of unity.** For `a b ≠ 0`, at most 26 ordered pairs `(z, w)` of
complex roots of unity satisfy `w + w⁻¹ = 2a + b (z + z⁻¹)`, with equality
exactly on the lines of `affine_cosines` that contain seven points. -/
theorem roots_of_unity (a b : ℝ) (hab : a*b ≠ 0) :
    let P := {p : ℂ × ℂ | (∃ n : ℕ, 0 < n ∧ p.1^n=1) ∧
                          (∃ n : ℕ, 0 < n ∧ p.2^n=1) ∧
                          p.2+p.2⁻¹ = 2*(a:ℂ)+(b:ℂ)*(p.1+p.1⁻¹)}
    let φ := (1 + Real.sqrt 5)/2
    P.encard ≤ 26 ∧
      (P.encard = 26 ↔ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨
                        ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) := by
  sorry

/-- **Gap off the sixteen lines.** For `a b ≠ 0` outside the equality criterion,
at most 24 ordered pairs of roots of unity satisfy the equation of
`roots_of_unity`. -/
theorem other_pairs (a b : ℝ) (hab : a*b ≠ 0) :
    let P := {p : ℂ × ℂ | (∃ n : ℕ, 0 < n ∧ p.1^n=1) ∧
                          (∃ n : ℕ, 0 < n ∧ p.2^n=1) ∧
                          p.2+p.2⁻¹ = 2*(a:ℂ)+(b:ℂ)*(p.1+p.1⁻¹)}
    let φ := (1 + Real.sqrt 5)/2
    ¬(({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) →
      P.encard ≤ 24 := by
  sorry

end SevenCosines
