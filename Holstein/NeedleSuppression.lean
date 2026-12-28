module

public import Holstein.NeedleStat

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


open scoped Classical

def summed (N : ℕ) [NeZero N] (q : Roads d L → ℂ) :=
  ∑ z, packet S v N b q z

include D k in
theorem suppression (h : 3 ≤ L) (e : 600 ≤ L) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t)
    {ε : ℝ} (u : Precise S ε) (i j : Roads d L) {s : ℂ} (r : ‖s‖ ≤ 1/4)
    {w : ℝ} (y : w ≤ 0) :
    ‖summed S v b N (route s (probe i j false)) -
      summed S v b N (route s (probe i j true))‖ ≤
      (2*overhead S.D 4) * (add_marks S.D.meet D k).prob (onNet b w i.1 j.1) := by
  rw [summed,summed,← Equiv.sum_comp (flipAt b w i.1 j.1)
    (packet S v N b (route s (probe i j true))),← sum_sub_distrib,Dist.prob_formula,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun z _ => ?_)
  by_cases f : onNet b w i.1 j.1 z
  · rw [stay_put z f,ite_eq_left f]
    exact (norm_sub_le ..).trans ((add_le_add
      (packet_le _ _ _ D k h e a c t u i j false r z)
      (packet_le _ _ _ D k h e a c t u i j true r z)).trans_eq (by ring))
  rw [packet,packet,crossing S v _ y i j s z f,sub_self,norm_zero,ite_eq_right f,mul_zero]

include D k in
theorem loss (h : 3 ≤ L) (e : 600 ≤ L) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t)
    {ε : ℝ} (u : Precise S ε) (i j : Roads d L) {s : ℂ} (r : ‖s‖ ≤ 1/4)
    {l : ℝ} (y : v < l) (g : l ∈ zone (32*S.D.c))
    (p : Favor S.D.meet (Gas.remainder b (activities (formula (N:=N) (L:=L) S))) l v)
    (m : 1 ≤ (L:ℝ)*|v-l|) {f : Sites d L → ℝ} (q : Slow d L f) :
    ‖summed S v b N (route s (probe i j false)) -
      summed S v b N (route s (probe i j true))‖ ≤
      (2*overhead S.D 4) * fading L (f i.1-f j.1) := by
  have C (z : Config d N L) (B) :
      (D.marks k z).prob (fun A => B ⊆ A) ≤ (3*dust)^B.card := Net.draw_sparse ..
  rw [fading,neg_sub]
  exact (suppression _ _ _ D k h e a c t u i j r (sub_nonpos.mpr y.le)).trans
    (mul_le_mul_of_nonneg_left (network_bound _ a b c D.small g k p m C q _ _)
      (by unfold overhead;have := cost_nn S.D c 4;positivity))

end Needle
end HH
