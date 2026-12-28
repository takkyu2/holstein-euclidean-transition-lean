module

public import Holstein.LogRatio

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
def drift (w w' : Finset V → ℝ) (i : V) :=
  (univ : Finset (Finset V)).sup' univ_nonempty fun A => |price w i A - price w' i A|

theorem drift_le {b : ℝ} (e : ∀ A, |price w i A - price w' i A| ≤ b) :
    drift w w' i ≤ b := sup'_le _ _ fun A _ => e A

theorem drift_ge (A : Finset V) : |price w i A - price w' i A| ≤ drift w w' i :=
  le_sup' (fun B => |price w i B - price w' i B|) (mem_univ A)

theorem drift_nn (w w' : Finset V → ℝ) (i : V) : 0 ≤ drift w w' i :=
  (abs_nonneg _).trans (drift_ge ∅)

variable (h : G.Light w) (p : G.Light w')
include h p

theorem telescope (A B : Finset V) (s : B ⊆ A) :
    |log (partition w B / partition w A) - log (partition w' B / partition w' A)| ≤
    ∑ j ∈ A \ B, drift w w' j := by
  induction num : (A \ B).card generalizing A with
  | zero =>
    have u := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp num)
    obtain rfl := Subset.antisymm s u
    simp [div_self (G.healthy h B).1.ne',div_self (G.healthy p B).1.ne']
  | succ n ih =>
    obtain ⟨i,b⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
    have e : A.erase i \ B = (A \ B).erase i := by ext;simp [and_assoc]
    have u : B ⊆ A.erase i :=
      fun k r => mem_erase.mpr ⟨fun a => (mem_sdiff.mp b).2 (a ▸ r),s r⟩
    have y := ih _ u (by rw [e,card_erase_of_mem b];omega)
    rw [← add_sum_erase _ _ b,← e]
    have f := drift_ge (i:=i) (w:=w) (w':=w') A
    unfold price ratio at f
    have g := (G.healthy h A).1.ne'
    have j := (G.healthy h (A.erase i)).1.ne'
    have k := (G.healthy p A).1.ne'
    have l := (G.healthy p (A.erase i)).1.ne'
    have r := (G.healthy h B).1.ne'
    have t := (G.healthy p B).1.ne'
    rw [log_div g j,log_div k l] at f
    rw [log_div r j,log_div t l] at y
    rw [log_div r g,log_div t k]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp f).1,(abs_le.mp f).2,(abs_le.mp y).1,(abs_le.mp y).2]

end Net

end Gas
end HH
