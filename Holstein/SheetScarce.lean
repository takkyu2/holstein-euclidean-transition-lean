module

public import Holstein.SheetExchange

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {a : Bool}
    {S : Run} [NeZero S.m] {u v : ℝ}
    (p : Panel d N L a S v)


open scoped Classical

theorem remove (p : Panel d N L a S v) (i : Sites d L) (A : Finset (Sites d L)) (h : i ∉ A) :
    p.law.prob (fun x => insert i A ⊆ troubled (Macro.turn a 1) x) ≤
      3*dust * p.law.prob (fun x => A ⊆ troubled (Macro.turn a 1) x) := by
  let w := Macro.turn a 1
  let F (y : Config d N L) := if A ⊆ troubled w y then p.law.w y else 0
  have z (x) : 0 ≤ F x := by unfold F;split;exact p.law.nn _;exact le_rfl
  rw [Dist.prob_formula]
  refine le_trans (b:=∑ x, ∑ b : Color, dust * F (interchange a b i x)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    have c (b : Color) : 0 ≤ dust * F (interchange a b i x) := mul_nonneg dust_pos.le (z _)
    split
    · next j =>
      have l : A ⊆ troubled w (interchange a (x i).1 i x) := by
        intro y m
        have t := mem_filter.mp (j (mem_insert_of_mem m))
        exact mem_filter.mpr ⟨mem_univ _,by
          rw [← intact i x a _ y (by simpa using (ne_of_mem_of_not_mem m h))]
          exact t.2⟩
      refine le_trans ?_ (single_le_sum (fun b _ => c b) (mem_univ (x i).1))
      simp only [F,ite_eq_left l]
      exact lead p _ _ (j (mem_insert_self ..))
    exact sum_nonneg fun b _ => c b
  have u (b : Color) : ∑ x, dust * F (interchange a b i x) =
      dust * p.law.prob (fun y => A ⊆ troubled w y) := by
    rw [Dist.prob_formula,← mul_sum,Equiv.sum_comp (interchange a b i) F]
    refine congrArg (dust * ·) (sum_congr rfl fun x _ => ?_)
    by_cases e : A ⊆ troubled w x <;> simp [F,e]
  rw [sum_comm,three,u,u,u]
  unfold w
  exact le_of_eq (by ring)

theorem sparse_large (p : Panel d N L a S v) :
    Web.Sparse p.law (troubled (Macro.turn a 1)) (fine _) := by
  intro A
  induction A using Finset.induction_on with
  | empty => exact (p.law.prob_le_one _).trans_eq (by simp)
  | @insert i A h ih =>
    rw [prod_insert h]
    exact (remove p i A h).trans (mul_le_mul_of_nonneg_left ih
      (mul_nonneg (by norm_num) dust_pos.le))

end Sheet
end HH
