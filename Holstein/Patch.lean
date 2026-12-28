module

public import Holstein.LogPrinciple

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {V : Type} [Fintype V] [DecidableEq V]
def patch (f : V → V) (i : V) := univ.filter fun j => f j = i
@[simp] theorem mem_patch (f : V → V) (i j : V) : j ∈ patch f i ↔ f j = i := by
  simp [patch]

theorem patch_cover (f : V → V) : univ.biUnion (patch f) = univ := by
  ext j; simp

theorem patch_sum (f : V → V) (g : V → ℝ) :
    ∑ i, ∑ j ∈ patch f i, g j = ∑ j, g j := by
  simp only [patch,sum_filter]
  rw [sum_comm]
  simp

theorem patch_card (f : V → V) : (∑ i, ((patch f i).card:ℝ)) = size V := by
  simpa [size] using patch_sum f (fun _ => (1:ℝ))

theorem tax_sum (f : V → V) (g : V → ℝ) {v w : V} :
    ∑ i, (if ¬(v ∈ patch f i ↔ w ∈ patch f i) then g i else 0) =
      if f v ≠ f w then g (f v) + g (f w) else 0 := by
  by_cases h : f v = f w
  · simp [h]
  have d (i : V) :
      (if ¬(v ∈ patch f i ↔ w ∈ patch f i) then g i else 0) =
      (if f v = i then g i else 0) + if f w = i then g i else 0 := by
    simp only [mem_patch]
    split_ifs <;> grind
  simp only [d,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,ite_eq_left h]

theorem retained (f : V → V) (c : ℝ) (v w : V) :
    ∑ i, (if v ∈ patch f i ∧ w ∈ patch f i then c else 0) =
      if f v ≠ f w then 0 else c := by
  by_cases h : f v = f w
  · simp [h]
  have g (i : V) : ¬(v ∈ patch f i ∧ w ∈ patch f i) := by simp;grind
  simp only [ite_eq_right (g _),sum_const_zero,ite_eq_left h]

def outside (f : V → V) (o : V) := (patch f o)ᶜ

theorem inside_card (f : V → V) (o : V) :
    ∑ i ∈ univ.erase o, ((patch f i).card:ℝ) = ((outside f o).card:ℝ) := by
  have g := patch_card f
  rw [← add_sum_erase _ _ (mem_univ o)] at g
  exact add_left_cancel (g.trans (Model.card_plus (patch f o)).symm)

end Wall
end HH
