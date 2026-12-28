module

public import Holstein.KeelPad

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {N : ℕ} [NeZero N] {n : ℤ}
variable (S : Trial ρ₀) [NeZero S.m] (s : 2*(S.m+1) < N)
    {V : Type} [Fintype V] [DecidableEq V]
variable (a : V → Color) (u : ℝ) (f : V → ℝ) (k : V → ℤ) (z : ∀ v, k v ∈ modes 1)
    {E : Type} [Fintype E] (g : E → V × V) (q : E → ℂ)

include s z in
theorem stability :
    (∑ t : V → Tri.Dial N, tone k (f+angles t) * Bend.entry S g q (tags a u (f+angles t))) =
      ∑ t : V → Tri.Dial N, tone k (angles t) * Bend.entry S g q (tags a u (angles t)) := by
  simp only [Bend.entry,trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,← sum_mul,grid S s a u f k z]

include s in
theorem constant :
    (∑ t : V → Tri.Dial N, Bend.entry S g q (tags a u (f+angles t))) =
      ∑ t : V → Tri.Dial N, Bend.entry S g q (tags a u (angles t)) := by
  simpa only [tone,character,wave,neg_zero,Int.cast_zero,zero_mul,
    Complex.exp_zero,prod_const_one,one_mul] using
    stability S s a u f (fun _ => 0) (fun _ => by simp [modes]) g q

end Keel
end HH
