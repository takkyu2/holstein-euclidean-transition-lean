module

public import Holstein.SheetScarce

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


open scoped Classical

def wind (o : Option Bool) (a : Bool) := if o = none then Macro.turn a 1 else -1

theorem sparse (p : Panel d N L a S v) :
    Web.Sparse p.law (troubled (wind ρ₀ a)) (fine _) := by
  cases ρ₀
  · exact sparse_large p
  rename_i j₀ _
  intro A
  by_cases e : A = ∅
  · exact (p.law.prob_le_one _).trans_eq (by simp [e])
  obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr e
  have r : p.law.prob (fun x => A ⊆ troubled (wind (some j₀) a) x) ≤ p.law.prob (fun _ => False) := by
    apply p.law.prob_mono
    intro x hx l
    have q := (mem_filter.mp (l h)).2
    have j := p.mem x hx i
    norm_num [wind,Tri.opposite] at q
    simp [q] at j
  refine r.trans ?_
  rw [Dist.prob_formula]
  simp only [ite_false,sum_const_zero]
  exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) dust_pos.le

def Panel.draw (p : Panel d N L a S v) (x : Config d N L) :=
  Net.draw dust_pos dust_le (p.light x) (p.inflate x)

def Panel.marked (p : Panel d N L a S v) := p.law.extend p.draw

theorem weight (p : Panel d N L a S v) (x : Config d N L) (A : Finset (Sites d L)) :
    p.marked.w (x,A) = fee S v x / Z S d L v * Net.ticket dust (localF S v x) A := by
  have q := ((grid p.hi L).healthy (p.light x) univ).1
  change fee S v x * Net.partition (localF S v x) univ / Z S d L v *
    (Net.ticket dust (localF S v x) A / Net.partition (localF S v x) univ) = _
  rw [mul_div_right_comm,mul_assoc,mul_div_cancel₀ _ q.ne']

end Sheet
end HH
