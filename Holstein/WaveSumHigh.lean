module

public import Holstein.WaveSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ} {s : ℝ}

omit [Module ℝ E] in
theorem merge_upper (h : ∀ i, upper (F i) v a) :
    upper (unite F) v a := by
  intro x
  let f (i) := exp (-F i (x+v)/2)
  let g (i) := exp (-F i (x-v)/2)
  have k : exp (-a/2)*total F x ≤ ∑ i, f i*g i := by
    rw [total,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have y := h i x
    unfold chord at y
    dsimp only [f,g]
    rw [← exp_add,← exp_add,exp_le_exp];linarith only [y]
  have t := (pow_le_pow_left₀ (mul_pos (exp_pos _) (total_pos ..)).le k 2).trans
    (sum_mul_sq_le_sq_mul_sq _ f g)
  have l (v : ℝ) : exp (v/2)^2 = exp v := by rw [sq,← exp_add];congr 1;ring
  simp only [f,g,l] at t
  change _ ≤ total F (x+v)*total F (x-v) at t
  rw [← undo,← undo,← undo,← exp_add,sq,← exp_add,← exp_add,exp_le_exp] at t
  unfold chord;linarith only [t]

theorem mass_after (p : ∀ i, Good d (F i)) (x) :
    mass (boltz (line (unite F) x d)) = total (fun i => Sweep d (F i)) x := by
  simp only [mass,boltz,line,undo]
  rw [show (fun t : ℝ => total F (x+t • d)) =
    fun t => ∑ i, boltz (line (F i) x d) t from rfl]
  rw [integral_finsetSum _ (fun i _ => Density.int (p i x))]
  refine sum_congr rfl fun i _ => ?_
  change mass (boltz (line (F i) x d)) = exp (-Sweep d (F i) x)
  rw [Sweep,free,neg_neg,exp_log (Density.size (p i x))]

end Wave
end HH
