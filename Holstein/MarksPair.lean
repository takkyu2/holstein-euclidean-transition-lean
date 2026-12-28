module

public import Holstein.MarksValue

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


variable {X : Type} [Fintype X] [DecidableEq X]
    (e : Equiv.Perm (Site X)) (u v : Infinity X)

theorem pair_name (x : Site X) : pairFull (e x) (change e u) (change e v) = pairFull x u v := by
  let A : Op (Label × ℕ) := of fun a b =>
    unitM (false,false) (false,true) a.1 b.1 * pairW b.2 a.2
  have b := change_slot e x A
  rw [as_embed,as_embed] at b
  exact congrArg (fun M => M u v) b

theorem avg_name (r : ℝ) : dividePair X r (change e u) (change e v) = dividePair X r u v := by
  simp only [dividePair,bareMean,Matrix.smul_apply,Matrix.sum_apply]
  exact congrArg (fun x : ℝ => (quantum r)⁻¹ • ((2*size X)⁻¹ • x))
    (Fintype.sum_equiv e _ _ fun x => (pair_name e u v x).symm).symm

theorem power_name (r : ℝ) (n : ℕ) :
    fullPower (dividePair X r) n (change e u) (change e v) =
      fullPower (dividePair X r) n u v := by
  induction n generalizing v with
  | zero => simp [fullPower,Matrix.one_apply]
  | succ n h =>
    rw [fullPower,of_apply,of_apply,← Equiv.tsum_eq (change e)]
    simp only [h,avg_name]

def swapGroups (X : Type) : Equiv.Perm (Site X) where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv _ := by simp
  right_inv _ := by simp

omit [DecidableEq X] in
theorem swap_read : readZ (change (swapGroups X) u) = ((readZ u).2,(readZ u).1) := rfl

omit [Fintype X] [DecidableEq X] in
theorem change_number (x : Basis X K) :
    number (change e x) = change e (number x) := rfl

end Marks
end HH
