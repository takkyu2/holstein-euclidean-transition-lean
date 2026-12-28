module

public import Holstein.AxialFull
public import Holstein.Angular
public import Holstein.MeshLimit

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


structure Along (l : Filter A) (m : A → ℕ) (q : A → Visits) (w : Text) : Prop where
  big : Tendsto m l atTop
  ready : ∃ δ > 0, ∀ᶠ i in l, Legal (q i) ∧ bareList (q i) = w ∧ δ ≤ start (q i)

structure MaskLimit (l : Filter A) (g : A → Cell.Spin → ℝ) (G : Cell.Spin → ℝ) : Prop where
  bounded : ∀ᶠ i in l, Masked (g i)
  cont : Continuous G
  limit : Masked G
  conv : ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ states, |chargeRead (g i) p - chargeRead G p| ≤ ε

theorem MaskLimit.cut (u : MaskLimit l g G) (s : ℝ) (a : Color) :
    MaskLimit l (fun i p => g i p * linearMask s a p) (fun p => G p * linearMask s a p) := by
  have w (f : Cell.Spin → ℝ) (d : Masked f) : Masked (fun p => f p * linearMask s a p) := by
    intro p b
    rw [chargeRead,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (linear_ok s a _ b)).trans (d _ b)
  refine ⟨u.bounded.mono fun _ f => w _ f,u.cont.mul (linear_cont _ _),w _ u.limit,?_⟩
  intro ε d
  filter_upwards [u.conv ε d] with i t p b
  rw [chargeRead,chargeRead,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (linear_ok s a _ b)).trans (t p b)

theorem stationary (e : Meeting c H x y s) (p : Center c H r h) (z : Tendsto m l atTop)
    (u : MaskLimit l g G) (v : Text) :
    Tendsto (fun i => wordValue (Fin (m i)) c (h (m i)) (g i) v) l
      (𝓝 (Phase.mix x y s (massAt r 0) (test G v))) := by
  have k := (static_center e p u.cont u.limit v).comp z
  have f : target x y s r (test G v) = Phase.mix x y s (massAt r 0) (test G v) := by
    simp only [target,Phase.mix,Pweight,Sweight,massAt,exp_zero,one_mul,add_comm r 2]
    ring
  rw [f] at k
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
