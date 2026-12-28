module

public import Holstein.HighSector

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem cost_lift (a : Tags X K) (v : Vec (Spins X)) (hv : mass v = 1) :
    cost (spread (fillIn a) v) = priceAll a := by
  rw [cost,← piece_ev]
  have q : piece (diagonal energy) a = diagonal fun _ => priceAll a := by
    ext σ τ
    simp only [piece,submatrix_apply,diagonal_apply,(filling _).eq_iff,atom_price]
  rw [q,ev_diag,← Finset.mul_sum,show (∑ i, v i ^2) = 1 from hv,mul_one]

theorem piece_cmp (hw : Budget w D) (hh : |h| ≤ D)
    (a : Tags X K) (v : Vec (Spins X)) (hv : mass v = 1) (t : ℝ)
    {δ : ℝ} (hδ : Bnd (gain K - J • spinGain K) δ) :
    |ev v (piece (flow K w (t^2) h 0) a) - priceAll a - t^2*ev v (spin w h)| ≤
      t^2 * (1026*D*priceAll a + δ*D*size X) := by
  have e := score_price hw hh a v hv
  have g := low_score hw v hv h hδ
  rw [piece_ev,zero_value,cost_lift a v hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add e g)) (sq_nonneg t))
  apply le_of_eq
  conv_rhs => rw [← abs_of_nonneg (sq_nonneg t),← abs_mul]
  rw [← abs_neg (_ - _ - _)]
  congr 1
  ring

theorem price_suppression (hw : Budget w D) (hh : |h| ≤ D) (hb : 0 ≤ β)
    (ht : 2052*D*t^2 ≤ 1) {δ : ℝ} (hδ : Bnd (gain K - J • spinGain K) δ)
    (a : Tags X K) :
    logZ (piece (flow K w (t^2) h 0) a) β - logZ (spin w h) (β*t^2) ≤
      β*t^2*δ*D*size X - β/2*priceAll a := by
  apply perturb (piece_T (flow_T ..) a) (spin_sym w h)
  intro v hv
  have e := (abs_le.mp (piece_cmp hw hh a v hv t hδ)).1
  linarith only [mul_le_mul_of_nonneg_left e hb,
    mul_le_mul_of_nonneg_right ht (mul_nonneg hb (all_nonneg a))]

theorem lower_price (hw : Budget w D) (hh : |h| ≤ D) (hb : 0 ≤ β)
    (t : ℝ) {δ : ℝ} (hδ : Bnd (gain K - J • spinGain K) δ) :
    logZ (spin w h) (β*t^2) - logZ (piece (flow K w (t^2) h 0) (floorTag X K)) β ≤
      β*t^2*δ*D*size X := by
  apply perturb (spin_sym w h) (piece_T (flow_T ..) _)
  intro v hv
  have e := (abs_le.mp (piece_cmp hw hh (floorTag X K) v hv t hδ)).2
  rw [floor_price] at e
  linarith only [mul_le_mul_of_nonneg_left e hb]

end Flow
end HH
