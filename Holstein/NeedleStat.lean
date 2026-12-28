module

public import Holstein.NeedleBounds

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


def logM (S : Run) (v : ℝ) (N L : ℕ) [NeZero N] [NeZero L] (b : d ≤ 3) :=
  size (Sites d L)*(ensemble S.D.meet
    (Gas.remainder b (activities (formula (N:=N) (L:=L) S))) v).pressure

def packet (N : ℕ) [NeZero N] (b : d ≤ 3) (q : Roads d L → ℂ) :=
  tilt (N:=N) S v (logM S v N L b) q

include D k in
theorem zero_packet (z : Sample d N L) :
    packet S v N b 0 z = ((add_marks S.D.meet D k).w z : ℂ) := by
  rcases z with ⟨x,A⟩
  have y (B) : marks S x v 0 B = ↑(real (streets _ _) S x v B) := by
    rw [marks,unchanged,real_eq];rfl
  have f (B) : mob (marks S x v 0) B = (activities (formula S) v x B : ℂ) := Fold.mob_real y B
  rw [mark_formula]
  simp only [packet,tilt,Net.token,Net.ticket,Net.totalC,Net.partition,Complex.ofReal_mul,
    Complex.ofReal_sum,Net.amplify,Net.inflate,f,Complex.ofReal_div,Complex.ofReal_pow]
  rfl

include D k in
theorem zero_sum :
    ∑ z, packet (L:=L) S v N b 0 z = 1 := by
  simp only [zero_packet _ _ _ D k,← Complex.ofReal_sum,Dist.total,Complex.ofReal_one]

include D k in
theorem packet_le (h : 3 ≤ L) (e : 600 ≤ L) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t)
    {ε : ℝ} (u : Precise S ε) (i j : Roads d L) (l : Bool) {s : ℂ} (r : ‖s‖ ≤ 1/4)
    (z : Sample d N L) :
    ‖packet S v N b (route s (probe i j l)) z‖ ≤
      overhead S.D 4 * (add_marks S.D.meet D k).w z := by
  rcases z with ⟨x,A⟩
  rw [packet,tilt,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (overhead_max i j S.D c)
    ((add_marks S.D.meet D k).nn _))
  rw [mark_formula,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (controlled b h e S a c t u x _ _ k (small i j l r) _ (Needle.four i j) (here i j s l) A) (exp_pos _).le

end Needle
end HH
