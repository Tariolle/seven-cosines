"""Connect the TT certificates to their hypotheses in Lean."""

from itertools import product

from certificate import L, conditions, s
from generate import runs


def case(lab, eq, dims, _bound):
    counts = tuple(map(int, lab[2:]))
    six = sum(counts) == 6
    v = "r s l" if six else "r s"
    va = v + " 0" * (4 - dims)
    el = "l" if six else "s"
    q = "q" if six else "(s^4+s^2)"
    conclusion = (
        "r+1 = 0 ∧ s+1 = 0 ∧ l^2+l = 0" if six else "r^4+r = 0 ∧ s^4+s = 0 ∧ (r+1)*(s+1) = 0"
    )
    hd = (
        f"theorem solve{lab} ({v}"
        + (" q" if six else "")
        + f" : E) (hr : r ≠ 0) (hs : s ≠ 0)\n    (H : casesTT {' '.join(lab[2:])} r s {el} {q}) :\n    {conclusion} := by\n"
    )
    hd += "  obtain ⟨h0,h1,h2,h3⟩ := H\n"
    if six:
        i = counts.index(2)
        hd += f"  have hq : q = bb r s l {i // 2} {i % 2} := by\n    have he := (h{i}.2 rfl).2.1\n    clear h0 h1 h2 h3\n    grind only\n  subst q\n"
    ell = s if not six else L
    rows = [conditions(i, j, ell) for i, j in product(range(2), repeat=2)]
    q0 = rows[counts.index(2)][1] if six else s**4 + s**2
    src = []
    h = "r*s"
    hn = "mul_ne_zero hr hs"
    for k, n in enumerate(counts):
        a, b, _, _ = rows[k]
        if n == 1:
            src.append(f"h{k}.1 rfl")
        if n == 2:
            if a + q0:
                src.append(f"(h{k}.2 rfl).1")
            if b + q0:
                src.append(f"(h{k}.2 rfl).2.1")
            h += f"*m r {el} {k // 2} {k % 2}"
            hn = f"mul_ne_zero ({hn}) (h{k}.2 rfl).2.2"
    if len(src) != len(eq[0]):
        raise ValueError(lab)
    hd += f"  have hn : {h} ≠ 0 := {hn}\n"
    for k, g in enumerate(src):
        hd += f"  have g{k} : ev {va} {lab}g{k} = 0 := by\n    conv_rhs => rw [← {g}]\n    clear * - {v}\n    simp only [{lab}g{k},ev,mono,sg,aa,bb,m,d]\n    grind only\n"
    hd += (
        f"  obtain ⟨t0,t1,t2⟩ := cert{lab} {v} " + " ".join(f"g{k}" for k in range(len(src))) + "\n"
    )
    hd += "  refine ⟨cancel_target _ _ hn ?_,cancel_target _ _ hn ?_,cancel_target _ _ hn ?_⟩\n"
    for k in range(3):
        hd += f"  · conv_rhs => rw [← t{k}]\n    clear * - {v}\n    simp only [{lab}t{k},ev,mono,m]\n    grind only\n"
    return hd


def produce(k, items):
    with open(f"Sept/Solve{k}.lean", "w", encoding="utf8") as f:
        f.write(f"""module

public import Sept.TT
public import Sept.TTCheck{k}
public import Mathlib.Tactic.ClearExcept

@[expose] public section

namespace Sept.TT
open Check
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {{E : Type}} [Field E] [CharP E 2]
""")
        f.writelines(case(*item) for item in items)
        f.write("end Sept.TT\n")


if __name__ == "__main__":
    for k in range(4):
        produce(k, list(runs())[1 + k :: 4])
