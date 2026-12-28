module

public import Holstein.LensContrast

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
open EndTrace Bridge Bundle Transition
variable {V : Type} [Fintype V] [DecidableEq V] [NeZero N]
variable (R : Trial ρ₀) [NeZero R.m] (u : ℝ)

def checkSites (w : Picks R V) (i j : Space R V) :=
  ∏ l, gate (w l) R.t (Period.split R V i l) (Period.split R V j l)

def testHeat (w : Picks R V) (A : COp (Space R V)) :=
  Matrix.of fun j i => (checkSites R w i j:ℂ) * A j i

omit [NeZero N] [NeZero R.m] [DecidableEq V] in
theorem pad_entry (w : Picks R V) (x : V → Tri.Spin N) (i j : Space R V) :
    Sew.pad R (observe R u w x) i j = (checkSites R w i j:ℂ) *
      Sew.pad R (style (u/slope R.D) ∘ x) i j := by
  simp only [checkSites,Complex.ofReal_prod,Marks.each,← prod_mul_distrib,observe,view,styleU,
    ← Complex.ofReal_div,Function.comp_apply]
  refine prod_congr rfl fun l _ => ?_
  rw [sensor_apply,Sew.Tag.selected,decode_encode]
  rfl

omit [NeZero N] [NeZero R.m] in
theorem seam (w : Picks R V) (x : V → Tri.Spin N) (A : COp (Space R V)) :
    trace (Sew.pad R (observe R u w x) * A) =
      trace (Sew.pad R (style (u/slope R.D) ∘ x) * testHeat R w A) := by
  simp only [trace,diag_apply,Matrix.mul_apply,testHeat,of_apply,pad_entry]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def measured (w : Picks R (Sites d L)) (x : Config d N L) :=
  Sew.read R (streets d L) (observe R u w x)

omit [NeZero N] [NeZero R.m] in
theorem graph_eq (a : 2 ≤ d) (w : Picks R (Sites d L)) (x : Config d N L) :
    measured R u w x = ↑(exp (totalW R.D x) * Net.partition (marks R u w x) univ) := by
  rw [measured,marks,Net.partition,Gas.recover,Complex.ofReal_mul,real_eq,
    Shard.full _ _ _ (Shard.cover L a)]
  simp only [toll]
  rw [mul_left_comm,← Complex.ofReal_mul]
  change _ = _ * (↑(exp (totalW R.D x) * exp (-totalW R.D x)) : ℂ)
  rw [← exp_add,add_neg_cancel,exp_zero,Complex.ofReal_one,mul_one]

end Lens
end HH
