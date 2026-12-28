module

public import Holstein.ChargePhase
public import Holstein.CornerTheorem

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}

def tuned (D : Junction) (m : ℕ) (u : ℝ) :=
  tunedField (Fin m) D.c (D.h m) (Period.slope D) u

structure Crossing (d m : ℕ) [NeZero m] (t : ℝ) (D : Junction) (u : ℝ) : Prop where
  low : 2 ≤ d
  high : d ≤ 3
  large : 1000000 ≤ D.c
  ratio : D.r = Ratio d D.c D.x D.y D.s
  hop : 0 < t
  cold : 1 ≤ beta D.c m t
  sharp : ∀ᶠ K in atTop, ∃ ε, Precise ⟨D,m,K,t⟩ ε
  tilt : u ∈ Wall.Model.middle (32*D.c)
  corner : DensityStep d m D.c t (field m t (tuned D m u)) (zc D.x D.y) D.s.1

theorem crossing (D : Junction) (hc : 1000000 ≤ D.c) (a : 2 ≤ d) (v : d ≤ 3)
    (r : D.r = Ratio d D.c D.x D.y D.s) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u, Crossing d m t D u := by
  filter_upwards [Z8.step D hc a v r,precision D hc] with m l k _
  filter_upwards [l,k] with t q y
  obtain ⟨b,g,u,h,i⟩ := q
  exact ⟨u,a,v,hc,r,b,g,y,h,i⟩

variable {D : Junction}

theorem Crossing.in_zone (w : Crossing d m t D u) : u ∈ zone (32*D.c) := by
  have q := w.tilt
  unfold Wall.Model.middle rangeField at q
  unfold zone rangeField
  constructor <;> linarith [w.large,q.1,q.2]

theorem Crossing.near (w : Crossing d m t D u) {x : ℝ} (l : |x - tuned D m u| ≤ 1/m) :
    ∃ v ∈ zone (32*D.c), x = tuned D m v ∧ (x < tuned D m u ↔ v < u) ∧
      (tuned D m u < x ↔ u < v) := by
  let A := D.c * size (Fin m) * Period.slope D
  have p : 0 < A := mul_pos (mul_pos D.meet.cpos (size_pos _)) D.meet.jump_pos
  have y : (1:ℝ)/m * A ≤ 2*D.c := by
    have n : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have j : Period.slope D ≤ 2 := (D.meet.q_bound.2).trans (by norm_num)
    simp only [A,size,Fintype.card_fin]
    field_simp
    linarith [mul_le_mul_of_nonneg_left j D.meet.cpos.le]
  let v := u + (x-tuned D m u)*A
  have b : |(x-tuned D m u)*A| ≤ 2*D.c := by
    rw [abs_mul,abs_of_pos p]
    exact (mul_le_mul_of_nonneg_right l p.le).trans y
  replace b := abs_le.mp b
  have a := w.tilt
  unfold Wall.Model.middle rangeField at a
  have z : v ∈ zone (32*D.c) := by
    unfold v zone rangeField
    constructor <;> linarith [w.large,b.1,b.2,a.1,a.2]
  refine ⟨v,z,?_,?_,?_⟩
  · change x = D.h m+(u+(x-(D.h m+u/A))*A)/A
    field_simp
    ring
  · rw [show v = u + _ from rfl,add_lt_iff_neg_left,← zero_mul A,mul_lt_mul_iff_left₀ p,sub_neg]
  rw [show v = u + _ from rfl,lt_add_iff_pos_right,mul_pos_iff_of_pos_right p,sub_pos]

end Z8
end HH
