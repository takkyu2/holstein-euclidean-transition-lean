module

public import Holstein.CornerDensity
public import Holstein.TriWalls

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}

theorem tilt_units (m : ℕ) [NeZero m] (ht : 0 < t) (hc : 0 < c) (hq : 0 < q)
    (k u v : ℝ) :
    2*m*beta c m t * (atTilt m c k t q v - atTilt m c k t q u) = 2*(v-u)/q := by
  have p := scale_pos m ht
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  unfold atTilt field tunedField beta
  simp only [size,Fintype.card_fin]
  field_simp
  ring

theorem tilt_support (ht : 0 < t) (hc : 0 < c) (hq : 0 < q) (hb : 1 ≤ beta c m t)
    (l : HasDerivWithinAt (bulk d m t (beta c m t)) a (Set.Iio (atTilt m c k t q u)) (atTilt m c k t q u))
    (r : HasDerivWithinAt (bulk d m t (beta c m t)) b (Set.Ioi (atTilt m c k t q u)) (atTilt m c k t q u))
    {p : ℝ} (i : p ∈ Set.Ioo a b) (e : v ≠ u) (z : ℝ) :
    2*(v-u)/q*(p-z) < residual d m c k t q z v - residual d m c k t q z u := by
  have w := maxwell hb l r (p:=1+p) ⟨by linarith [i.1],by linarith [i.2]⟩
    (show atTilt m c k t q v ≠ atTilt m c k t q u from
      (rises m ht hq hc).injective.ne e)
  rw [add_sub_cancel_left] at w
  have h := mul_lt_mul_of_pos_left w (show 0 < 2*m*beta c m t from
    mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos m))) (by linarith))
  have y := congrArg (fun s => s*p) (tilt_units m ht hc hq k u v)
  change _ < 2*m*beta c m t * bulk d m t _ (atTilt m c k t q v) - _ -
    (2*m*beta c m t * bulk d m t _ (atTilt m c k t q u) - _)
  simp only [div_eq_mul_inv] at y ⊢
  linarith only [h,y]

end Z8
end HH
