module

public import Holstein.WaveSplit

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

theorem free_off {f g : ℝ → ℝ} (p : Valid f) {r : ℝ} (e : ∀ x, f x = g x + r) :
    free f = free g + r := by
  have w : boltz g = fun x => exp r * boltz f x := by
    funext x
    rw [boltz,boltz,e,← exp_add];congr 1;ring
  rw [free,free,w,mass_scale,log_mul (exp_pos _).ne' (Density.size p).ne',log_exp];ring

theorem cut_flat (I : Submodule ℝ E) (d x : E) (s : ℝ) :
    I.starProjection (x+s • cut I d) = I.starProjection x := by
  have e : I.starProjection (cut I d) = 0 := sub_eq_self.mp (cut_eq (cut_orth I d))
  rw [map_add,map_smul,e,smul_zero,add_zero]

theorem more (r : allowed (project l j) (fill j k U)) (x : E) :
    reduce (project l j) (fill j k U) x =
      reduce (l++j) U x + k/2*‖(space j).starProjection x‖^2 := by
  induction l generalizing x with
  | nil => rfl
  | cons d l ih =>
    rw [show project (d::l) j = cut (space j) d::project l j from rfl,allowed] at r
    rw [show project (d::l) j = cut (space j) d::project l j from rfl,
      reduce,List.cons_append,reduce,Sweep,Sweep]
    refine free_off (r.1 x) (fun t => ?_)
    have h := (space (l++j)).smul_mem t
      ((space (l++j)).neg_mem (other_end l j (inside _ d)))
    rw [line,line,ih r.2,cut_flat,cut,sub_eq_add_neg,smul_add,← add_assoc,slides _ h]

theorem fill_append (r : allowed (project l j) (fill j k U)) :
    fill (project l j) k (fill j k U) = fill (l++j) k U := by
  funext x
  have g := ((space j).mem_orthogonal' _).mp (project_orth l j (inside _ x)) _ (inside _ x)
  rw [fill,more r,fill,split_proj,norm_add_sq_real,g];ring

end Wave
end HH
