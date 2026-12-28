module

public import Holstein.SheetPlain
public import Holstein.SheetFlip

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
variable (p : Panel d N L a S v)
variable {A : Finset (Sites d L)} {x : Config d N L} {φ : Sites d L → Bool}


theorem cancel (g : Web.ConstantOn (grid p.hi L).stars (troubled (wind ρ₀ a) x ∪ A) φ) :
    p.marked.w (repaint (Macro.turn a 1) φ x,A) = p.marked.w (x,A) := by
  rw [weight,weight]
  by_cases h : keep ρ₀ x
  · rw [basic_fee p h g]
    unfold Net.ticket Net.partition
    refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun C r => ?_))
    rw [Net.inflate,Net.inflate,partial_symmetry p h g C (mem_powerset.mp r)]
  have t (y : Config d N L) (e : ¬keep ρ₀ y) : fee S v y = 0 :=
    le_antisymm (not_lt.mp (mt (fee_pos _ _ _).2.mp e)) (fee_pos _ _ _).1
  rw [t x h,t _ (mt (keep_mirror ..).mp h),zero_div,zero_mul,zero_mul]

theorem odd (p : Panel d N L a S v) {f : Sites d L → ℝ} (g : Slow d L f) (i j : Sites d L)
    (F : Tri.Spin N → Tri.Spin N → ℝ) (n : ∀ x y, |F x y| ≤ 1)
    (k : ∀ x y, F x (mirror (Macro.turn a 1) N y) = -F x y) :
    |p.law.avg (fun z => F (z i) (z j))| ≤ exp (f j - f i) := by
  let w := wind ρ₀ a
  let r := Macro.turn a 1
  rw [← Dist.extend_avg _ p.draw]
  refine (p.marked.odd_average (fun t => F (t.1 i) (t.1 j)) (fun _ => n _ _)
    (onNet p.hi w i j) (flipAt p.hi w r j) ?_ ?_).trans (walk p g i j)
  · intro t
    exact cancel p (flag_on _ (troubled w t.1 ∪ t.2) j)
  intro t h
  obtain ⟨u,y⟩ := distant r t h
  rw [u,y,k]

end Sheet
end HH
