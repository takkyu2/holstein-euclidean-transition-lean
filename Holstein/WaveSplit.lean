module

public import Holstein.WaveAppend

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j : List E}

def project (l j : List E) := l.map (cut (space j))

theorem project_le (l j : List E) : space (project l j) ≤ space (l++j) := by
  intro x h
  obtain ⟨v,y,rfl⟩ := (cut_space _ _ _).mp h
  exact cut_mem (other_end _ _) (one_end _ _ y)

theorem project_orth (l j : List E) : space (project l j) ≤ (space j)ᗮ := by
  intro x h
  obtain ⟨v,_,rfl⟩ := (cut_space _ _ _).mp h
  exact cut_orth _ _

theorem split_space (l j : List E) : space (l++j) = space (project l j) ⊔ space j := by
  refine le_antisymm ?_ (sup_le (project_le _ _) (other_end _ _))
  rw [translate_space]
  refine sup_le ?_ le_sup_right
  intro x h
  exact Submodule.mem_sup.mpr ⟨_,(cut_space _ _ _).mpr ⟨_,h,rfl⟩,_,inside _ _,cut_slice _ _⟩

theorem split_proj (l j : List E) (x : E) :
    (space (l++j)).starProjection x =
      (space (project l j)).starProjection x + (space j).starProjection x := by
  let A := space (project l j)
  let B := space j
  let T := space (l++j)
  let z := A.starProjection x + B.starProjection x
  have y : z ∈ T := T.add_mem (project_le _ _ (inside A x)) (other_end _ _ (inside B x))
  have u : x-z ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w h
    dsimp [T] at h
    rw [split_space] at h
    obtain ⟨v,a,b,r,rfl⟩ := Submodule.mem_sup.mp h
    have d := (A.mem_orthogonal _).mp (cut_orth A x) _ a
    have e := (B.mem_orthogonal _).mp (cut_orth B x) _ r
    have f := (B.mem_orthogonal' _).mp (project_orth _ _ a) _ (inside B x)
    have g := (B.mem_orthogonal _).mp (project_orth _ _ (inside A x)) _ r
    rw [cut,inner_sub_right] at d e
    simp only [z,inner_add_left,inner_sub_right,inner_add_right,f,g]
    linarith
  have f := T.sub_mem y (inside T x)
  have g : z-T.starProjection x ∈ Tᗮ := by
    have r := (Tᗮ).sub_mem (cut_orth T x) u
    rwa [cut,sub_sub_sub_cancel_left] at r
  exact (sub_eq_zero.mp (show z-T.starProjection x = 0 by
    have w := (T.mem_orthogonal _).mp g _ f
    rw [real_inner_self_eq_norm_sq] at w
    exact norm_eq_zero.mp (by nlinarith))).symm

end Wave
end HH
