module

public import Holstein.BendExpress

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

open Period Tri Wall Gas Product Wall.Model
variable {d N L : ℕ} [NeZero L] [NeZero N] (S : Run) [NeZero S.m] (v : ℝ) (b : d ≤ 3)
    (D : Rich S.D.c b (activities (Shard.formula (d:=d) (N:=N) (L:=L) S)))
    (k : v ∈ zone (32*S.D.c)) (h : 3 ≤ L) (a : 2 ≤ d) (t : 0 < S.t)
    (r : S.D.r = Ratio d S.D.c S.D.x S.D.y S.D.s) (n : 2*S.m < N)


def finiteZ (S : Run) [NeZero S.m] (v : ℝ) (F : Roads d L → ℝ) :=
  cutFlux (Z8.wire d S.m L) S.t (Z8.field S.m S.t (atU S v)) S.time (Bend.attach F S.m) S.K

theorem start (F : Roads d L → ℝ) :
    finiteZ S v F 0 = ↑(onReal (finiteZ S v F) 0) := by
  apply Complex.ext
  · simp [onReal]
  rw [Complex.ofReal_im]
  simpa only [finiteZ,Complex.ofReal_zero] using
    (cut_real (Z8.wire d S.m L) S.t (Z8.field S.m S.t (atU S v)) S.time
      (Bend.attach F S.m) S.K 0).1

include D k h a t r n in
theorem standard (F : Roads d L → ℝ) (s : ℂ) :
    finiteZ S v F s = (onReal (finiteZ S v F) 0 : ℂ) *
      Needle.summed S v b N (Needle.route s F) := by
  have y : Needle.route 0 F = 0 := by funext j;simp [Needle.route]
  rw [← start,finiteZ,physical_sum h F S v s t n,physical_sum h F S v 0 t n,y,
    Needle.standard S v b D k h a r]

end Bend
end HH
