module

public import Holstein.KuboOverlap

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

open Osc (ladder)
variable {i j k : Ion K}

def prev (i : Ion K) : Ion K := (i.1,⟨i.2.val-1,by have := i.2.isLt;omega⟩)
def after (i : Ion K) (a : i.2.val < K) : Ion K := (i.1,⟨i.2.val+1,by omega⟩)

theorem previous (z : ladder K i j ≠ 0) : i = prev j := by
  obtain ⟨g,h⟩ := Osc.live z
  exact Prod.ext g (Fin.ext (by simp only [prev,← h,Nat.add_sub_cancel]))

theorem back (i : Ion K) : ladder K (prev i) i = √(i.2.val:ℝ) := by
  by_cases p : i.2.val = 0
  · simp [ladder,prev,p]
  simp [ladder,prev,Nat.sub_add_cancel (show 1 ≤ i.2.val by omega)]

theorem product_down (A : Op (Ion K)) (i j : Ion K) :
    (A * ladder K) i j = √(j.2.val:ℝ) * A i (prev j) := by
  rw [Matrix.mul_apply,sum_eq_single (prev j),back,mul_comm]
  · exact fun _ _ l => mul_eq_zero_of_right _ (not_not.mp (mt previous l))
  exact fun l => (l (mem_univ _)).elim

theorem product_up (A : Op (Ion K)) (i j : Ion K) :
    ((ladder K)ᵀ * A) i j = √(i.2.val:ℝ) * A (prev i) j := by
  change (((ladder K)ᵀ * A)ᵀ) j i = _
  rw [transpose_mul,transpose_transpose,product_down,transpose_apply]

theorem step (A : Op (Ion K)) (i j : Ion K) (a : i.2.val < K) :
    (ladder K * A) i j = √(↑(i.2.val+1):ℝ) * A (after i a) j := by
  rw [Matrix.mul_apply,sum_eq_single (after i a)]
  · simp [ladder,after]
  · intro k _ z
    apply mul_eq_zero_of_left
    by_contra p
    obtain ⟨l,e⟩ := Osc.live p
    exact z (Prod.ext l.symm (Fin.ext e.symm))
  exact fun l => (l (mem_univ _)).elim

theorem tip (A : Op (Ion K)) (i j : Ion K) (a : ¬i.2.val < K) :
    (ladder K * A) i j = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => mul_eq_zero_of_left ?_ _
  by_contra p
  have := (Osc.live p).2
  have := k.2.isLt
  omega

end Kubo
end HH
