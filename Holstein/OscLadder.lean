module

public import Holstein.OscLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

/-- In the shifted number basis. The physical annihilation operator is
this matrix minus the electronic excess charge. -/
def ladder (k : ℕ) : Op (Ion k) :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2.val+1 = j.2.val then √(j.2.val:ℝ) else 0

def side (b : Bool) (k : ℕ) := if b then (ladder k)ᵀ else ladder k

variable {k : ℕ} {i j l : Ion k}

theorem live (h : ladder k i j ≠ 0) : i.1 = j.1 ∧ i.2.val+1 = j.2.val := by
  by_contra a
  exact h (ite_eq_right a)

theorem scalar (b : Bool) (h : side b k i j ≠ 0) :
    (side b k i j)^2 ≤ atom j + (if b then 1 else 0) := by
  cases b
  · have u := live (show ladder k i j ≠ 0 from h)
    change (ladder k i j)^2 ≤ atom j + 0
    rw [ladder,of_apply,ite_eq_left u,sq_sqrt (by positivity),atom]
    split <;> linarith
  · have u := live (show ladder k j i ≠ 0 from h)
    change (ladder k j i)^2 ≤ atom j + 1
    rw [ladder,of_apply,ite_eq_left u,sq_sqrt (by positivity),atom,← u.2,Nat.cast_add,Nat.cast_one]
    split <;> linarith

theorem column (b : Bool) (a : side b k i j ≠ 0) (h : side b k l j ≠ 0) : i = l := by
  cases b
  · obtain ⟨s,g⟩ := live (show ladder k i j ≠ 0 from a)
    obtain ⟨t,f⟩ := live (show ladder k l j ≠ 0 from h)
    exact Prod.ext (s.trans t.symm) (Fin.ext (by omega))
  · obtain ⟨s,g⟩ := live (show ladder k j i ≠ 0 from a)
    obtain ⟨t,f⟩ := live (show ladder k j l ≠ 0 from h)
    exact Prod.ext (s.symm.trans t) (Fin.ext (by omega))

theorem row (b : Bool) (a : side b k i j ≠ 0) (h : side b k i l ≠ 0) : j = l := by
  cases b
  · exact column true a h
  · exact column false a h

end Osc
end HH
