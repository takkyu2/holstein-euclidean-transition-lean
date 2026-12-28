module

public import Holstein.WallRatio

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {X : Type} [Fintype X] {P Q : X → Prop} {W : X → ℝ} {δ : ℝ}
open scoped Classical

theorem group_event {Y : Type} [Fintype Y] (f : X → Y) (W : X → ℝ) (P : X → Prop) :
    ∑ i, normZ W (fun x => P x ∧ f x = i) = normZ W P := by
  unfold normZ
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [share,h]

theorem subevent (h : ∃ x, P x) (W : X → ℝ) (Q : X → Prop) :
    (boltz W P h).prob Q ≤ δ ↔ normZ W (fun x => P x ∧ Q x) ≤ δ * normZ W P := by
  rw [shares,div_le_iff₀ (normZ_pos _ h)]

theorem split_event {Y : Type} [Fintype Y] (f : X → Y) (h : ∃ x, P x)
    (e : ∀ y, P y → ∀ u : ∃ x, P x ∧ f x = f y,
      (boltz W (fun x => P x ∧ f x = f y) u).prob Q ≤ δ) :
    (boltz W P h).prob Q ≤ δ := by
  rw [subevent,← group_event f,← group_event f W P,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases a : ∃ y, P y ∧ f y = i
  · obtain ⟨y,j,rfl⟩ := a
    have u := (subevent ⟨y,j,rfl⟩ W Q (P:=fun x => P x ∧ f x = f y)).mp
      (e y j ⟨y,j,rfl⟩)
    have g : (fun x => (P x ∧ Q x) ∧ f x = f y) = (fun x => (P x ∧ f x = f y) ∧ Q x) :=
      funext fun _ => propext (by tauto)
    rwa [g]
  · rw [normZ_zero W (P:=fun x => (P x ∧ Q x) ∧ f x = i)
        (by rintro ⟨x,j,l⟩;exact a ⟨x,j.1,l⟩),normZ_zero W a,mul_zero]

end Wall
end HH
