module

public import Holstein.WardGauge
public import Holstein.BendProfile

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period
variable {d L m K : ℕ} [NeZero L] [NeZero m] (h : 3 ≤ L) (F : Roads d L → ℝ)
    (q : Sites d L → ℝ)


def diff (q : Sites d L → ℝ) (e : Roads d L) := q (streets d L e).1 - q (streets d L e).2

def lifts (m : ℕ) (q : Sites d L → ℝ) (i : Site (Z8.Index d m L)) := q i.2.1

include h
theorem along (m : ℕ) [NeZero m] :
    gradient (lifts m q) (Bend.attach F m) (Bend.attach (F+diff q) m) (Z8.wire d m L) := by
  rintro ⟨x,y⟩ v
  obtain ⟨j,rfl⟩ := (Z8.wire_one x y).mp ((Z8.binary _).resolve_left v)
  rcases j with j|⟨i,r⟩
  · simp [Bend.attach,Z8.offset,Bend.stay,Gauge.slope,lifts,left,right]
  cases r
  · let a := x.1 - Period.shift i
    have g : a + Period.shift i = x.1 := sub_add_cancel ..
    have l (B : Roads d L → ℝ) : Bend.link B x.1 a = -B (a,i) := by
      rw [Bend.back,show Bend.link B a x.1 = B (a,i) by
        simpa only [g] using Bend.ahead h B a i]
    have p : (x + Z8.offset (.inr (i,false))).1 = a := by
      simp [a,Period.shift,Z8.offset,Z8.delta,sub_eq_add_neg,Pi.single_neg]
    simp only [Bend.attach,p,l,Gauge.slope,lifts,left,right,Pi.add_apply,diff,streets,g]
    ring
  change Bend.link (F+diff q) x.1 (x.1+Period.shift i) =
    Bend.link F x.1 (x.1+Period.shift i) + (q x.1 - q (x.1+Period.shift i))
  rw [Bend.ahead h,Bend.ahead h]
  rfl

end Ward
end HH
