module

public import Holstein.PortActs

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {A : Type} {l : Filter A} {m : A → ℕ} {q : A → Visits} {w : Text}
    {c H x y r : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}
    {g : A → Cell.Spin → ℝ} {G : Cell.Spin → ℝ}
variable {b : Bool}

theorem MaskLimit.tint (u : MaskLimit l g G) (s : ℝ) (a : Color) :
    MaskLimit l (fun i p => g i p * partMask s a p) (fun p => G p * partMask s a p) := by
  have w (f : Cell.Spin → ℝ) (d : Masked f) : Masked (fun p => f p * partMask s a p) := by
    intro p b
    rw [chargeRead,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (part_ok s a _ b)).trans (d _ b)
  refine ⟨u.bounded.mono fun _ f => w _ f,u.cont.mul (part_cont _ _),w _ u.limit,?_⟩
  intro ε d
  filter_upwards [u.conv ε d] with i t p b
  rw [chargeRead,chargeRead,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (part_ok s a _ b)).trans (t p b)

theorem fixed_mean (p : Pinned b c H x y s h) (z : Tendsto m l atTop)
    (u : MaskLimit l g G) (v : Text) :
    Tendsto (fun i => wordValue (Fin (m i)) c (h (m i)) (g i) v) l
      (𝓝 (pureValue x y s b (test G v))) := by
  have k := (p.2 _ u.cont u.limit v).comp z
  have a : Tendsto (fun i => wordValue (Fin (m i)) c (h (m i)) (g i) v -
      wordValue (Fin (m i)) c (h (m i)) G v) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [u.conv _ (half_pos he),z.eventually (eventually_gt_atTop 0)] with i b hi
    let : NeZero (m i) := ⟨hi.ne'⟩
    have d : Bnd (readOp (Fin (m i)) (g i) - readOp (Fin (m i)) G) (ε/2) := by
      rw [readOp,readOp,diagonal_sub]
      refine Bnd.diag (half_pos he).le fun j => ?_
      obtain ⟨y,rfl⟩ := (Macro.join _).surjective j
      exact b (point y) ⟨in_disk _,in_disk _⟩
    rw [Real.dist_eq,sub_zero,wordValue,wordValue,← read_sub,← sub_mul]
    exact (read_norm (d.mul (eval_bound _ _)) _ _).trans_lt (by linarith)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using a.add k

end Port
end HH
