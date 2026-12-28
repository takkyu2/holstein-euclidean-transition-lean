module

public import Holstein.PortLaw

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


theorem moving_time (e : Meeting c H x y s) (p : Center c H r h) (z : Along l m q w)
    (u : MaskLimit l g G) (v : Text) :
    Tendsto (fun i => timeValue (Fin (m i)) c (h (m i)) (g i) v (q i)) l
      (𝓝 (Phase.mix x y s (massAt r 0) (test G (v ++ w)))) := by
  have a : Tendsto (fun i => timeValue (Fin (m i)) c (h (m i)) (g i) v (q i) -
      wordValue (Fin (m i)) c (h (m i)) (g i) (v ++ w)) l (𝓝 0) := by
    obtain ⟨δ,d,j⟩ := z.ready
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have t := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).atTop_mul_const
        (half_pos d)))
    have k : Tendsto (fun T => (w.length+1:ℝ) * Transport.error T δ) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,Transport.error,id_eq,mul_zero] using
        (t.const_mul 4).const_mul (w.length+1:ℝ)
    obtain ⟨T,b,f⟩ := ((eventually_ge_atTop (0:ℝ)).and (k.eventually_lt_const he)).exists
    have a := ((beta_small c).mul_const 32).const_mul (4 * exp (1+T))
    rw [zero_mul,mul_zero] at a
    have o : |H| < Δ := by rw [abs_of_pos e.field.1];linarith [e.field.2]
    filter_upwards [z.big.eventually (eventually_gt_atTop 0),
      z.big.eventually (a.eventually_lt_const zero_lt_one),
      z.big.eventually (p.1.abs.eventually_lt_const o),u.bounded,j] with i hi d' m' g' b'
    let : NeZero (m i) := ⟨hi.ne'⟩
    have y := (masked_bnd (Fin (m i)) g').mul (eval_bound (Fin (m i)) v)
    rw [mul_one] at y
    rw [Real.dist_eq,sub_zero,timeValue,wordValue,eval_append,← Matrix.mul_assoc,← b'.2.1]
    refine (chrono_uniform m'.le b'.1 y e.cpos b d'.le).trans_lt (lt_of_le_of_lt ?_ f)
    have r' : (q i).length = w.length := by rw [← b'.2.1,bareList,List.length_map]
    rw [r']
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by norm_num)) (by positivity)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [b'.2.2]) b)
  simpa only [sub_add_cancel,zero_add] using a.add (stationary e p z.big u (v ++ w))

end Port
end HH
