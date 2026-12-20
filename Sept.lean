module

public import Sept.Circle

@[expose] public section

/-!
Sharp affine bound and equality classification for rational-angle cosines.
See `Sept.Main` for the individual results and `Sept.Count` for a parametrization.
-/

namespace Sept

theorem affine_cosines (a b : ℝ) (hab : a*b ≠ 0) :
    let S := {x : ℝ | (∃ r : ℚ, x = Real.cos (2 * Real.pi * r)) ∧
                        ∃ r : ℚ, a+b*x = Real.cos (2 * Real.pi * r)}
    let φ := (1 + Real.sqrt 5)/2
    S.encard ≤ 7 ∧
      (S.encard = 7 ↔ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨
                       ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) :=
  ⟨seven hab,seven_iff hab⟩

theorem roots_of_unity (a b : ℝ) (hab : a*b ≠ 0) :
    let P := {p : ℂ × ℂ | (∃ n : ℕ, 0 < n ∧ p.1^n=1) ∧
                          (∃ n : ℕ, 0 < n ∧ p.2^n=1) ∧
                          p.2+p.2⁻¹ = 2*(a:ℂ)+(b:ℂ)*(p.1+p.1⁻¹)}
    let φ := (1 + Real.sqrt 5)/2
    P.encard ≤ 26 ∧
      (P.encard = 26 ↔ ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ} ∨
                        ({2*|a|,2*|a/b|} : Set ℝ) = {1,φ⁻¹}) :=
  ⟨twenty_six hab,twenty_six_iff hab⟩

theorem extremal_parametrization (a b : ℝ) (hab : a*b ≠ 0) :
    (solutions a b).encard = 7 ↔ (a,b) ∈ Set.range line := by
  rw [seven_iff hab,← special_iff_range]
  simp [hab]

theorem extremal_root_lines :
    {p : ℝ × ℝ | p.1*p.2 ≠ 0 ∧ (pairs p.1 p.2).encard=26}.encard = 16 := by
  have H : {p : ℝ × ℝ | p.1*p.2 ≠ 0 ∧ (pairs p.1 p.2).encard=26} =
      {p : ℝ × ℝ | p.1*p.2 ≠ 0 ∧ Special p.1 p.2} := by
    ext p
    exact and_congr_right (fun h ↦ twenty_six_iff h)
  rw [H,sixteen]

#print axioms Sept.affine_cosines
#print axioms Sept.roots_of_unity
#print axioms Sept.extremal_lines
#print axioms Sept.extremal_parametrization
#print axioms Sept.extremal_root_lines
#print axioms Sept.attained
#print axioms Sept.other_pairs
#print axioms Sept.great_circle

end Sept
