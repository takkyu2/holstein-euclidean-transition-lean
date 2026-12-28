module

public import Holstein.LightCount

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net

variable {w w' : Finset V → ℝ}

def Certified (w : Finset V → ℝ) (A : Finset V) :=
  0 < partition w A ∧ ∀ i, |ratio w i A - 1| ≤ 1/2

omit [Fintype V] in
theorem cut_down (A B : Finset V) (s : B ⊆ A) (p : ∀ C ⊆ A, Certified w C) :
    partition w B / partition w A ≤ 2^(A \ B).card := by
  induction num : (A \ B).card generalizing A with
  | zero =>
    have u := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp num)
    obtain rfl := Subset.antisymm s u
    rw [pow_zero,div_self (p _ Subset.rfl).1.ne']
  | succ n ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
    obtain ⟨j,v⟩ := mem_sdiff.mp hi
    have u : B ⊆ A.erase i := fun k r => mem_erase.mpr ⟨fun e => v (e ▸ r),s r⟩
    have l : (A.erase i \ B).card = n := by
      rw [show A.erase i \ B = (A \ B).erase i by ext; simp [and_assoc],card_erase_of_mem hi]
      omega
    have r := p _ Subset.rfl
    have g := p _ (erase_subset i A)
    have a := ih _ u (fun _ k => p _ (k.trans (erase_subset i A))) l
    have t : 1/2 ≤ partition w A / partition w (A.erase i) := by
      change 1/2 ≤ ratio w i A
      linarith only [(abs_le.mp (r.2 i)).1]
    rw [le_div_iff₀ g.1] at t
    rw [div_le_iff₀ g.1] at a
    rw [div_le_iff₀ r.1,pow_succ]
    linarith only [a,mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ)≤2^n)]

theorem reduce (g : G.Light w) (b : 0 < partition w (A.erase i)) :
    ratio w i A - 1 = ∑ C ∈ G.clan i A,
      w C * (partition w (A \ G.halo C) / partition w (A.erase i)) := by
  rw [ratio,G.recurrence g A i,add_div,div_self b.ne',add_sub_cancel_left,sum_div]
  simp only [mul_div_assoc]

end Net

end Gas
end HH
