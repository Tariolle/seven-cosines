module

public import Sept

public section

/-!
# Seven cosines on a line: proofs

The statements below are those of `Challenge.lean`, word for word. Each is
obtained from the development in `Sept`, where `Sept.solutions a b` is the set
`S` of first coordinates, `Sept.pairs a b` is the set `P` of pairs of roots of
unity and `Sept.Special a b` is the equality criterion with `Sept.phi = φ`.
-/

namespace SevenCosines

theorem affine_cosines (a b : ℝ) (hab : a*b ≠ 0) :
    let S := {x : ℝ | (∃ r : ℚ, x = Real.cos (2 * Real.pi * r)) ∧
                        ∃ r : ℚ, a+b*x = Real.cos (2 * Real.pi * r)}
    let φ := (1 + Real.sqrt 5)/2
    S.encard ≤ 7 ∧
      (S.encard = 7 ↔ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨
                       ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) :=
  Sept.affine_cosines a b hab

theorem extremal_lines :
    {p : ℝ × ℝ | p.1*p.2 ≠ 0 ∧
      {x : ℝ | (∃ r : ℚ, x = Real.cos (2 * Real.pi * r)) ∧
               ∃ r : ℚ, p.1+p.2*x = Real.cos (2 * Real.pi * r)}.encard = 7}.encard = 16 :=
  Sept.extremal_lines

theorem roots_of_unity (a b : ℝ) (hab : a*b ≠ 0) :
    let P := {p : ℂ × ℂ | (∃ n : ℕ, 0 < n ∧ p.1^n=1) ∧
                          (∃ n : ℕ, 0 < n ∧ p.2^n=1) ∧
                          p.2+p.2⁻¹ = 2*(a:ℂ)+(b:ℂ)*(p.1+p.1⁻¹)}
    let φ := (1 + Real.sqrt 5)/2
    P.encard ≤ 26 ∧
      (P.encard = 26 ↔ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨
                        ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) :=
  Sept.roots_of_unity a b hab

theorem other_pairs (a b : ℝ) (hab : a*b ≠ 0) :
    let P := {p : ℂ × ℂ | (∃ n : ℕ, 0 < n ∧ p.1^n=1) ∧
                          (∃ n : ℕ, 0 < n ∧ p.2^n=1) ∧
                          p.2+p.2⁻¹ = 2*(a:ℂ)+(b:ℂ)*(p.1+p.1⁻¹)}
    let φ := (1 + Real.sqrt 5)/2
    ¬(({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) →
      P.encard ≤ 24 :=
  fun h ↦ Sept.other_pairs hab h

#print axioms affine_cosines
#print axioms extremal_lines
#print axioms roots_of_unity
#print axioms other_pairs

end SevenCosines
