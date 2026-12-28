module

public import Holstein.InterfacePrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {X : Type} [Fintype X] {P Q : X → Prop} {W : X → ℝ} {δ : ℝ}
open scoped Classical

def share (W : X → ℝ) (P : X → Prop) (x : X) := if P x then exp (W x) else 0
def normZ (W : X → ℝ) (P : X → Prop) := ∑ x, share W P x

omit [Fintype X] in
theorem share_nn (W : X → ℝ) (P : X → Prop) (x : X) : 0 ≤ share W P x := by
  unfold share; split <;> positivity

theorem normZ_nn (W : X → ℝ) (P : X → Prop) : 0 ≤ normZ W P :=
  sum_nonneg fun x _ => share_nn W P x

theorem normZ_pos (W : X → ℝ) (h : ∃ x, P x) : 0 < normZ W P := by
  obtain ⟨x,l⟩ := h
  exact sum_pos' (fun i _ => share_nn W P i)
    ⟨x,mem_univ _,by rw [share,ite_eq_left l];exact exp_pos _⟩

theorem normZ_zero (W : X → ℝ) (h : ¬∃ x, P x) : normZ W P = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (fun l => h ⟨i,l⟩)

theorem normZ_le (W : X → ℝ) (h : ∀ x, P x → Q x) : normZ W P ≤ normZ W Q := by
  refine sum_le_sum fun x _ => ?_
  by_cases e : P x
  · simp [share,e,h x e]
  rw [share,ite_eq_right e]
  exact share_nn ..

theorem normZ_union (W : X → ℝ) {I : Type} (s : Finset I) (F : I → X → Prop)
    (h : ∀ x, P x → ∃ i ∈ s, F i x) :
    normZ W P ≤ ∑ i ∈ s, normZ W (F i) := by
  unfold normZ
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases e : P x
  · obtain ⟨i,k,l⟩ := h x e
    exact (show share W P x = share W (F i) x by simp [share,e,l]).trans_le
      (single_le_sum (f:=fun j => share W (F j) x) (fun j _ => share_nn ..) k)
  rw [share,ite_eq_right e]
  exact sum_nonneg fun _ _ => share_nn ..

def boltz (W : X → ℝ) (P : X → Prop) (h : ∃ x, P x) : Dist X where
  w x := share W P x / normZ W P
  nn _ := div_nonneg (share_nn ..) (normZ_nn ..)
  total := by rw [← sum_div];exact div_self (normZ_pos W h).ne'

theorem supported (W : X → ℝ) (h : ∃ x, P x) (x : X) :
    0 < (boltz W P h).w x ↔ P x := by
  change 0 < share W P x / normZ W P ↔ _
  rw [div_pos_iff_of_pos_right (normZ_pos W h),share]
  split <;> simp_all [exp_pos]

theorem shares (W : X → ℝ) (h : ∃ x, P x) (Q : X → Prop) :
    (boltz W P h).prob Q = normZ W (fun x => P x ∧ Q x) / normZ W P := by
  rw [Dist.prob_formula,normZ,sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases g : Q i <;> simp [boltz,share,g]

end Wall
end HH
