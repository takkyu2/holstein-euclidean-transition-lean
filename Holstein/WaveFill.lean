module

public import Holstein.WaveProfile

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

def fill (l : List E) (k : ℝ) (U : E → ℝ) (x : E) :=
  reduce l U x + k/2 * ‖(space l).starProjection x‖^2

theorem fill_chord (l : List E) (k : ℝ) (U : E → ℝ) (x v) :
    chord (fill l k U) x v =
      chord (reduce l U) x v + k * ‖(space l).starProjection v‖^2 := by
  simp only [chord,fill,map_add,map_sub,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem fill_lines (l : List E) (k : ℝ) (p : Lines (reduce l U)) :
    Lines (fill l k U) := by
  intro x v
  exact (p x v).add (by fun_prop :
    Continuous (fun t : ℝ => k/2 * ‖(space l).starProjection (x+t • v)‖^2))

theorem recenter (l : List E) (U : E → ℝ) (x) :
    reduce l U (cut (space l) x) = reduce l U x := by
  rw [cut,sub_eq_add_neg,slides U ((space l).neg_mem (inside _ x))]

theorem Profile.fill_close (p : Profile I k m P U) (g : space l ≤ I) (b : basis l) :
    Profile I k m P (fill l k U) := by
  obtain ⟨j,h⟩ := (p.rigid g).law le_rfl b
  refine ⟨p.valid,p.strong,p.err,fill_lines _ _ h,?_,?_⟩
  · intro v x
    have t : lower (reduce l U) v ((k-m)*‖cut (space l) v‖^2 - P v) := by
      refine descend j fun z a y => le_trans ?_ (p.lo _ y)
      rw [p.valid.same _ _ (g a)]
      have i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (cut_min _ v a) 2) p.strong.le
      linarith only [i]
    rw [fill_chord,pythagoras (space l) v]
    linarith only [t x,mul_nonneg p.err (sq_nonneg ‖(space l).starProjection v‖)]
  intro v x
  have r := ascend j (p.hi (cut (space l) v)) x
  have y : chord (reduce l U) x v = chord (reduce l U) x (cut (space l) v) := by
    have a := (space l).neg_mem (inside (space l) v)
    rw [chord,chord,cut,← add_sub_assoc,sub_eq_add_neg (x+v),slides _ a,
      sub_sub_eq_add_sub,add_sub_right_comm x,slides _ (inside (space l) v)]
  rw [fill_chord,pythagoras (space l) v,y]
  linarith only [r,mul_nonneg p.err (sq_nonneg ‖(space l).starProjection v‖)]

end Wave
end HH
