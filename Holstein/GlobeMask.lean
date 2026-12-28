module

public import Holstein.GlobeRestore
public import Holstein.GlowResponse

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} {a x y z : Sites d L} {i j k : Fin d}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
variable {A B C D : Finset (Roads d L)} {H W : Glow.Field d L}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}

def spanOn (A : Finset (Roads d L)) : Submodule ℝ (Glow.Field d L) where
  carrier := {F | ∀ e ∉ A, F e = 0}
  zero_mem' _ _ := rfl
  add_mem' := by intro v w a b e y; rw [PiLp.add_apply,a _ y,b _ y,add_zero]
  smul_mem' := by intro s v a e y; rw [PiLp.smul_apply,a _ y,smul_zero]

theorem on_iff : F ∈ spanOn A ↔ ∀ e ∉ A, F e = 0 := Iff.rfl

theorem off_iff : F ∈ spanOn Aᶜ ↔ ∀ e ∈ A, F e = 0 := by simp [on_iff]

theorem span_in (h : A ⊆ B) : spanOn A ≤ spanOn B :=
  fun _ p _ j => p _ (mt (@h _) j)

theorem to_off (h : Disjoint A B) : spanOn A ≤ spanOn Bᶜ :=
  span_in (fun _ e => mem_compl.mpr (disjoint_left.mp h e))

theorem mask_on (A : Finset (Roads d L)) (F : Glow.Field d L) :
    limitTo A F ∈ spanOn A := fun _ e => val_off e

theorem rest_off (A : Finset (Roads d L)) (F : Glow.Field d L) :
    F - limitTo A F ∈ spanOn Aᶜ := off_iff.mpr fun _ e => by rw [PiLp.sub_apply,val_on e,sub_self]

theorem mask_cost (A : Finset (Roads d L)) (F : Glow.Field d L) :
    ‖limitTo A F‖ ≤ ‖F‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [part_sq]
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem mask_add (h : G ∈ spanOn Aᶜ) : limitTo A (F+G) = limitTo A F := by
  ext e
  by_cases t : e ∈ A
  · rw [val_on t,val_on t,PiLp.add_apply,off_iff.mp h e t,add_zero]
  rw [val_off t,val_off t]

end Globe
end HH
