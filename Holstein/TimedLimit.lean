module

public import Holstein.Chronology

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace


variable {c H x y r : ℝ} {s : Cell.Spin} {h f ℓ : ℕ → ℝ} {l : ℝ} {g : Cell.Spin → ℝ}
    {q : Visits}

theorem clock_decay (z : Legal q) :
    Tendsto (fun T => (q.length+1:ℝ)*error T (start q)) atTop (𝓝 0) := by
  have a := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).atTop_mul_const
      (half_pos (start_pos z))))
  simpa only [Function.comp_apply,Transport.error,id_eq,mul_zero] using
    (a.const_mul 4).const_mul (q.length+1:ℝ)

def timeValue (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g : Cell.Spin → ℝ)
    (w : Text) (q : Visits) := chrono c h (readOp X g * eval X w) q

theorem time_near (e : Meeting c H x y s) (t : Tendsto f atTop (𝓝 H)) (d : Masked g)
    (w : Text) (z : Legal q) :
    Tendsto (fun n => timeValue (Fin n) c (f n) g w q -
      wordValue (Fin n) c (f n) g (w ++ bareList q)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨T,u,j⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((clock_decay z).eventually (gt_mem_nhds he))).exists
  have a := ((beta_small c).mul_const 32).const_mul (4 * exp (1+T))
  rw [zero_mul,mul_zero] at a
  have l : |H| < Δ := by rw [abs_of_pos e.field.1];linarith [e.field.2]
  filter_upwards [eventually_gt_atTop 0,a.eventually (gt_mem_nhds zero_lt_one),
    t.abs.eventually (gt_mem_nhds l)] with n hn v b
  let : NeZero n := ⟨hn.ne'⟩
  have i := (masked_bnd (Fin n) d).mul (eval_bound (Fin n) w)
  rw [mul_one] at i
  rw [Real.dist_eq,sub_zero,timeValue,wordValue,eval_append,← Matrix.mul_assoc]
  exact (chrono_uniform (le_of_lt b) z i e.cpos u (le_of_lt v)).trans_lt j

theorem time_tilt (e : Meeting c H x y s) (a : Center c H r h) (p : 0 < r)
    (t : Tendsto ℓ atTop (𝓝 l)) (u : Continuous g) (d : Masked g) (w : Text) (z : Legal q) :
    Tendsto (fun n => timeValue (Fin n) c (atTilt c x y s h ℓ n) g w q)
      atTop (𝓝 (tiltedValue x y s r l (test g (w ++ bareList q)))) := by
  have k := (time_near e (tilt_near e a t) d w z).add (displaced e a p t u d (w ++ bareList q))
  simpa only [sub_add_cancel,zero_add] using k

theorem time_far (e : Meeting c H x y s) (a : Center c H r h) (p : 0 < r) (b : Bool)
    (t : Tendsto ℓ atTop atTop) (i : Tendsto (far h ℓ c x y s b) atTop (𝓝 H))
    (u : Continuous g) (d : Masked g) (w : Text) (z : Legal q) :
    Tendsto (fun n => timeValue (Fin n) c (far h ℓ c x y s b n) g w q)
      atTop (𝓝 (pureValue x y s b (test g (w ++ bareList q)))) := by
  have k := (time_near e i d w z).add (static_far e a p b t i u d (w ++ bareList q))
  simpa only [sub_add_cancel,zero_add] using k

theorem timed_moments (d : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s h, Meeting c H x y s ∧ Center c H (Ratio d c x y s) h ∧
      ∀ ℓ : ℕ → ℝ, ∀ l, Tendsto ℓ atTop (𝓝 l) →
      ∀ g : Cell.Spin → ℝ, Continuous g → Masked g → ∀ w : Text, ∀ q : Visits, Legal q →
      Tendsto (fun n => timeValue (Fin n) c (atTilt c x y s h ℓ n) g w q)
        atTop (𝓝 (tiltedValue x y s (Ratio d c x y s) l (test g (w ++ bareList q)))) := by
  obtain ⟨H,x,y,s,h,e,a,_⟩ := center_law d c hc
  exact ⟨H,x,y,s,h,e,a,fun _ _ t _ u b w _ z => time_tilt e a (exp_pos _) t u b w z⟩

end Moment
end HH
