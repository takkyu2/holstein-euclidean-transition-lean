module

public import Holstein.GlobeChange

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
variable {A B C D : Finset (Roads d L)} {H : Glow.Field d L} {W : Glow.Field d L → ℝ}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}

structure Reserve (I : Submodule ℝ (Glow.Field d L)) (k m : ℝ) (P : Glow.Field d L → ℝ)
    (B : Finset (Roads d L)) (δ : ℝ) (U : Glow.Field d L → ℝ) : Prop where
  valid : Penalty I P
  err : 0 ≤ m
  allowance : 0 ≤ δ
  strong : m + δ < k
  lines : Lines U
  lo : ∀ v, Wave.lower U v ((k-m)*‖v‖^2-P v-δ*‖limitTo B v‖^2)
  hi : ∀ v, upper U v ((k+m)*‖v‖^2)

theorem Reserve.start (p : Profile I k m P U) (y : 0 ≤ δ) (u : m+δ < k) :
    Reserve I k m P ∅ δ U := by
  refine ⟨p.valid,p.err,y,u,p.lines,fun v x => ?_,p.hi⟩
  rw [part_sq,sum_empty,mul_zero,sub_zero]
  exact p.lo v x

theorem Reserve.profile (p : Reserve I k m P B δ U) : Profile I k (m+δ) P U := by
  refine ⟨p.valid,sub_pos.mpr p.strong,add_nonneg p.err p.allowance,p.lines,?_,?_⟩
  · intro v x
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mask_cost B v) 2) p.allowance
    linarith only [p.lo v x,h]
  intro v x
  linarith only [p.hi v x,mul_nonneg p.allowance (sq_nonneg ‖v‖)]

theorem Reserve.restore_of (p : Reserve I k m P B δ U) (g : space o' ≤ I) (b : basis o')
    (t : space o' ≤ spanOn Bᶜ) : Reserve I k m P B δ (restore o' k U) := by
  obtain ⟨j,_⟩ := (p.profile.rigid g).law le_rfl b
  refine ⟨p.valid,p.err,p.allowance,p.strong,(p.profile.restore_of g b).lines,?_,?_⟩
  · intro v x
    have h : Wave.lower (reduce o' U) v
        ((k-m)*‖cut (space o') v‖^2 - P v - δ*‖limitTo B v‖^2) := by
      refine descend j fun z a y => le_trans ?_ (p.lo _ y)
      rw [p.valid.same _ _ (g a),mask_add (t a)]
      have i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (cut_min _ v a) 2) (show 0 ≤ k-m by linarith only [p.strong,p.allowance])
      linarith only [i]
    rw [restore_chord,pythagoras (space o') v]
    linarith only [h x,mul_nonneg p.err (sq_nonneg ‖(space o').starProjection v‖)]
  intro v x
  have r := ascend j (p.hi (cut (space o') v)) x
  have y : chord (reduce o' U) x v = chord (reduce o' U) x (cut (space o') v) := by
    have a := (space o').neg_mem (inside (space o') v)
    rw [chord,chord,cut,← add_sub_assoc,sub_eq_add_neg (x+v),slides _ a,
      sub_sub_eq_add_sub,add_sub_right_comm x,slides _ (inside (space o') v)]
  rw [restore_chord,pythagoras (space o') v,y]
  linarith only [r,mul_nonneg p.err (sq_nonneg ‖(space o').starProjection v‖)]

end Globe
end HH
