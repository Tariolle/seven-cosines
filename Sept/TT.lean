module

public import Sept.Checker

@[expose] public section

namespace Sept
noncomputable section
namespace TT
variable {E : Type} [Field E] [CharP E 2]

def m (r l i j : E) := r+i+(l+j)
def d (r s l j : E) := l+j+r+s

def aa (r s l i j : E) :=
  let k := r+i
  let z := l+j
  let p := r^4+r^2+i*(r^2+r)
  let c := k*r+z*s+k
  let M := m r l i j
  let D := d r s l j
  p + j*(l^2+l) + k*M*(1+M*D)+c*M^2+r*M^3
def bb (r s l i j : E) :=
  let k := r+i
  let z := l+j
  let c := k*r+z*s+k
  let C := k^2*r^2+z^2*s^2+z*s+r
  let M := m r l i j
  let D := d r s l j
  C + j*(l^2+l) + k*D^3+c*D^2+r*(D+M*D^2)
def sg (r s l q i j : E) :=
  let A := aa r s l i j + q
  let B := bb r s l i j + q
  (m r l i j)^4*B^2+A*B+(d r s l j)^4*A^2

def need (n : ℕ) (r s l q i j : E) : Prop :=
  (n = 1 → sg r s l q i j = 0) ∧
  (n = 2 → (aa r s l i j + q = 0 ∧ bb r s l i j + q = 0 ∧ m r l i j ≠ 0))

def casesTT (a b c d : ℕ) (r s l q : E) : Prop :=
  need a r s l q 0 0 ∧ need b r s l q 0 1 ∧ need c r s l q 1 0 ∧ need d r s l q 1 1

theorem cancel_target (x h : E) (hh : h ≠ 0) (e : (h*x)^2 = 0) : x = 0 := by
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp e)).resolve_left hh

end TT
end
end Sept