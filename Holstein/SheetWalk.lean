module

public import Holstein.SheetDraw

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


theorem walk (p : Panel d N L a S v) {f : Sites d L → ℝ} (g : Slow d L f) (i j : Sites d L) :
    p.marked.prob (onNet p.hi (wind ρ₀ a) i j) ≤ exp (f j - f i) := by
  have n (x : Sites d L) : 0 ≤ fine (Sites d L) x := mul_nonneg (by norm_num) dust_pos.le
  have m (x : Config d N L) (B) : (p.draw x).prob (fun D => B ⊆ D) ≤ (3*dust)^B.card :=
    Net.draw_sparse ..
  apply le_trans _ (active_reach (sparse p) n m (gentle p.hi g)
    (seed_pays f) (seed_margin _) i j)
  exact p.marked.prob_mono fun _ _ b =>
    lift_more (fun l e => mem_biUnion.mpr ⟨l,e,mem_singleton_self l⟩) b

theorem wrong (p : Panel d N L a S v) (i : Sites d L) :
    p.law.prob (fun x => Tri.opposite (wind ρ₀ a) (x i).1) ≤ 3*dust := by
  classical
  simpa [fine,troubled] using sparse p {i}

theorem honest (p : Panel d N L false S v) (o : ∀ i j, p.law.prob
    (fun x => (x i).1 ≠ (x j).1) ≤ tolerance S.D.c) : Confident p.law := by
  intro i j
  have s : wind ρ₀ false = -1 := by cases ρ₀ <;> rfl
  have h := wrong p i
  norm_num [s,Tri.opposite] at h
  have g : dust ≤ 1/5000 := by
    rw [dust,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (50000:ℝ)])
  refine (p.law.either_event (F:=fun x => (x i).1 = .sc)
    (G:=fun x => (x i).1 ≠ (x j).1) (fun _ t => t)).trans ?_
  linarith [(Tri.allowed p.cold).2,o i j]

end Sheet
end HH
