module

public import Holstein.WaveMean

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

theorem pass (p : Density f) (r : Density h) {u : ℝ → ℝ} (s : ℝ)
    (a : Monotone (fun x => cumulative h (u x) - s * cumulative f x)) :
    s * mass f ≤ mass h := by
  have b (x y : ℝ) (l : x ≤ y) : s * (cumulative f y - cumulative f x) ≤ mass h := by
    have e : cumulative h (u x) - s * cumulative f x ≤
      cumulative h (u y) - s * cumulative f y := a l
    linarith only [e,(r.inside (u x)).1,(r.inside (u y)).2]
  have m := (p.top.sub (p.bottom.comp tendsto_neg_atTop_atBot)).const_mul s
  rw [sub_zero] at m
  exact le_of_tendsto m ((eventually_ge_atTop 0).mono fun x l => b _ _ (neg_le_self l))

theorem midpoint (p : Density f) (q : Density g) (r : Density h)
    (d : ∀ x y, f x * g y ≤ h ((x+y)/2)^2) : mass f * mass g ≤ mass h ^ 2 := by
  let s := mass g / mass f
  let t (x : ℝ) := inv g (s * cumulative f x)
  let u (x : ℝ) := (x+t x)/2
  have z : 0 < s := div_pos q.size p.size
  have a (x) := ((r.rate (u x)).comp x
    (((hasDerivAt_id' x).add (p.transport q x)).div_const 2)).sub ((p.rate x).const_mul (√s))
  have l : √s * mass f ≤ mass h := by
    apply pass p r (u:=u)
    refine monotone_of_deriv_nonneg (fun x => (a x).differentiableAt) (fun x => ?_)
    have b := sub_nonneg.mpr (speed (p.pos x) (q.pos (t x)) (r.pos (u x)) z (d x (t x)))
    exact b.trans_eq (a x).deriv.symm
  have y := p.size
  have j := pow_le_pow_left₀ (by positivity) l 2
  rw [mul_pow,Real.sq_sqrt z.le] at j
  refine le_trans (le_of_eq ?_) j
  unfold s;field_simp

end Wave
end HH
