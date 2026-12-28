module

public import Holstein.NeedleSuppression

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

open Period Tri Wall Web Wall.Model
variable {d N L : ℕ} [NeZero L] [NeZero N] (S : Run) (v : ℝ) (b : d ≤ 3)
    (D : Rich S.D.c b (activities (formula (d:=d) (N:=N) (L:=L) S)))
    (k : v ∈ zone (32*S.D.c))


def principal (S : Run) (N : ℕ) [NeZero N] (v : ℝ) (q : Roads d L → ℂ) :=
  ∑ x : Config d N L, (massW S (v / slope S.D) x:ℂ) *
    Bend.entry S (streets d L) q (styleU S.D v ∘ x)

variable (h : 3 ≤ L) (a : 2 ≤ d) (r : S.D.r = Macro.Ratio d S.D.c S.D.x S.D.y S.D.s)
include h a r

theorem score_one (q : Roads d L → ℂ) (x : Config d N L) (P : ℝ) :
    (massW S (v / slope S.D) x:ℂ) * Bend.entry S (streets d L) q (styleU S.D v ∘ x) =
    (exp (Period.base S N d L v + P) : ℂ) * (exp (plain S.D.meet v x - P) : ℂ) *
      marks S x v q univ := by
  have e : (∑ i, Shard.basic (streets d L) S.D (styleU S.D v ∘ x) i) = totalW S.D x :=
    sum_congr rfl fun i _ => Shard.toll _ _ _ _ _
  rw [marks,full_entry _ _ _ _ (cover _ a),e,mul_comm (Bend.entry ..),
    ← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,← exp_add,← exp_add,ledger S r,
    Tri.plain,Period.score h]
  simp only [sum_const_zero,Period.base]
  congr 3;ring

theorem score_all (q : Roads d L → ℂ) :
    principal S N v q =
      (exp (Period.base S N d L v + logM S v N L b) : ℂ) * summed S v b N q := by
  rw [principal,summed,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [score_one S v h a r _ x (logM S v N L b)]
  simp only [packet,tilt,← mul_sum,Net.sum_token dust_pos,Net.totalC,recover,mul_assoc]

include D k in
theorem standard (q : Roads d L → ℂ) :
    principal S N v q = principal (d:=d) (L:=L) S N v 0 * summed S v b N q := by
  have z : summed (L:=L) S v b N 0 = 1 := zero_sum _ _ _ D k
  rw [score_all S v b h a r q,score_all S v b h a r 0,z,mul_one]

end Needle
end HH
