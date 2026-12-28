module

public import Holstein.MatchSpin

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem ground_pair (a : Tags X K) (e : Edge X)
    (p : a (left e) = empty K) (q : a (right e) = empty K) :
    piece (bond e (gain K)) a = piece (bond e (gain K)) (floorTag X K) := by
  ext σ τ
  change bond e (gain K) (fillIn a σ) (fillIn a τ) =
    bond e (gain K) (fillIn (floorTag X K) σ) (fillIn (floorTag X K) τ)
  simp only [bond,embed,of_apply,put_filled,(filling _).eq_iff]
  simp only [view,fillIn,p,q,floorTag]
  exact if_congr Iff.rfl rfl rfl

theorem drift (a : Tags X K) (v : Vec (Spins X)) (hv : mass v = 1) (e : Edge X) :
    |ev (spread (fillIn a) v) (bond e (gain K)) -
      ev (spread (fillIn (floorTag X K)) v) (bond e (gain K))| ≤
      1024*(price (a (left e))+price (a (right e))) := by
  have p := nonnegative (a (left e))
  have q := nonnegative (a (right e))
  by_cases u : a (left e) = empty K ∧ a (right e) = empty K
  · rw [← piece_ev,← piece_ev,ground_pair a e u.1 u.2,sub_self,abs_zero]
    positivity
  have r (b : Tags X K) :
      |ev (spread (fillIn b) v) (bond e (gain K))| ≤ 256 := by
    exact (((gain_bound K).bond' e).expect _).trans_eq (by rw [spread_mass (filling _),hv,mul_one])
  refine (abs_sub _ _).trans ((add_le_add (r a) (r (floorTag X K))).trans ?_)
  rcases not_and_or.mp u with h|h <;> linarith [expensive h]

theorem drift_bonus (hw : Budget w D) (a : Tags X K) (v : Vec (Spins X))
    (hv : mass v = 1) :
    |ev (spread (fillIn a) v) (bonus K w) -
      ev (spread (fillIn (floorTag X K)) v) (bonus K w)| ≤
        1024*D*priceAll a := by
  simp only [bonus,ev_sum,ev_smul,← sum_sub_distrib,← mul_sub]
  refine (sum_test _ hw.2.2.1 (drift a v hv)).trans ?_
  have r := hw.2.2.ends (fun i => price (a i)) (fun _ => nonnegative _)
  simp_rw [mul_left_comm (_ ^ 2) (1024:ℝ)]
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left r (by norm_num)

omit [DecidableEq X] in
theorem drift_charge (a : Tags X K) (σ : Spins X) :
    |total (fillIn a σ) - total (fillIn (floorTag X K) σ)| ≤ 2*priceAll a := by
  rw [total,total,← sum_sub_distrib,priceAll,Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  have z := nonnegative (a i)
  by_cases h : (a i).1 = true
  · have p : a i ≠ empty K := fun g => by simp [g,empty] at h
    simpa [charge,fillIn,h,floorTag,empty] using expensive p
  · simp [charge,fillIn,h,floorTag,empty,z]

omit [DecidableEq X] in
theorem piece_total (a : Tags X K) :
    piece (diagonal total) a = diagonal (fun σ => total (fillIn a σ)) := by
  ext σ τ
  simp only [piece,submatrix_apply,diagonal_apply,(filling _).eq_iff]

theorem charge_price (a : Tags X K) (v : Vec (Spins X)) (hv : mass v = 1) :
    |ev (spread (fillIn a) v) (diagonal total) -
      ev (spread (fillIn (floorTag X K)) v) (diagonal total)| ≤ 2*priceAll a := by
  rw [← piece_ev,← piece_ev,piece_total,piece_total,ev_diag,ev_diag,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have q : ∑ i, 2 * priceAll a * (v i)^2 = 2*priceAll a := by
    rw [← Finset.mul_sum,show (∑ i, v i ^2) = 1 from hv,mul_one]
  refine le_trans (sum_le_sum ?_) q.le
  intro i _
  rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (v i))]
  exact mul_le_mul_of_nonneg_right (drift_charge a i) (sq_nonneg _)

theorem score_price (hw : Budget w D) (hh : |h| ≤ D)
    (a : Tags X K) (v : Vec (Spins X)) (hv : mass v = 1) :
    |score w h (spread (fillIn a) v) -
      score w h (spread (fillIn (floorTag X K)) v)| ≤ 1026*D*priceAll a := by
  rw [score,score,add_sub_add_comm,← mul_sub]
  refine (abs_add_le ..).trans ((add_le_add (drift_bonus hw a v hv) ?_).trans_eq
    (show 1024*D*priceAll a + D*(2*priceAll a) = 1026*D*priceAll a by ring))
  rw [abs_mul]
  exact mul_le_mul hh (charge_price a v hv) (abs_nonneg _) hw.pos.le

end Flow
end HH
