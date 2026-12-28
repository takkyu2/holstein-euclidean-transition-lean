module

public import Holstein.Microscopic

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

theorem chord (x y t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exp ((1-t)*x+t*y) ≤ (1-t)*exp x + t*exp y := by
  have p (i : Bool) : 0 ≤ if i then t else 1-t := by
    cases i; exact sub_nonneg.mpr ht.2; exact ht.1
  have s : ∑ i : Bool, (if i then t else 1-t) = 1 := by rw [Fintype.sum_bool];simp
  have e := jensen_exp p s (fun i => if i then y else x) rfl
  rw [Fintype.sum_bool,Fintype.sum_bool] at e
  simpa only [Bool.false_eq_true,ite_true,ite_false,add_comm] using e

theorem shorten_Z {I : Type} [Fintype I] [DecidableEq I] (A : Op I)
    (b u t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (e : t*b=2*u) :
    sumZ A (b-u) ≤ (1-t)*sumZ A b + t*sumZ A (b/2) := by
  unfold sumZ Z
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold weight
  refine le_trans (le_of_eq ?_) (chord _ _ t ht)
  congr 1
  linarith only [congrArg (· * ev (frame A i) A) e]

variable {X : Type} [Fintype X] [DecidableEq X] {w : Edge X → ℝ}
    {D h b u : ℝ}

theorem weaken (hw : Budget w D) (h b : ℝ) (hu : 0 ≤ u) (p : ℝ × ℕ) :
    Dom (microMat w h p) (microMat w h p) (b/p.1^2) (b/p.1^2-u) (u*eps X D h p) := by
  intro v m
  have e : -eps X D h p ≤ ev v (microMat w h p) := by
    have q := (abs_le.mp (atom_control hw m p.1 (p.1^2*h))).2
    unfold eps microMat
    linarith only [q,cost_nonneg v]
  linarith only [mul_le_mul_of_nonneg_left e hu]

theorem shifted_limit (hw : Budget w D) (h : ℝ) (hb : 0 < b) (hu : 0 ≤ u) :
    Tendsto (fun p : ℝ × ℕ => sumZ (microMat w h p) (b/p.1^2-u)) joint
      (𝓝 (Z (Flow.spin w h) (frame (Flow.spin w h)) b)) := by
  have a := Z_limit hw h hb
  have c := Z_limit hw h (half_pos hb)
  have q := ((eps_limit X D h).const_mul u).neg.rexp.mul a
  rw [mul_zero,neg_zero,Real.exp_zero,one_mul] at q
  let ratio := fun p : ℝ × ℕ => 2*u*p.1^2/b
  have v : Tendsto ratio joint (𝓝 0) := by
    simpa [ratio] using (((vanishes.pow 2).const_mul (2*u)).div_const b)
  have r := ((v.const_sub 1).mul a).add (v.mul c)
  rw [sub_zero,one_mul,zero_mul,add_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' q r ?_ ?_
  · filter_upwards with p
    rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact comparison (micro_sym ..) (micro_sym ..) (weaken hw h b hu p)
  · filter_upwards [positive,v.eventually_le_const zero_lt_one] with p hp l
    have d : ratio p ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold ratio;positivity,l⟩
    have e : ratio p * (b/p.1^2) = 2*u := by unfold ratio;field_simp
    have m := shorten_Z (microMat w h p) (b/p.1^2) u _ d e
    rw [show b/p.1^2/2=b/2/p.1^2 by ring] at m
    exact m

end Word
end HH
