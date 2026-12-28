module

public import Holstein.RelaySites

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V I R : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [CommSemiring R]


omit [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] in
theorem rel_sum {E : Type} (e : V ≃ I) (s : Finset E) (F : E → Matrix I I R) :
    rel e (∑ i ∈ s, F i) = ∑ i ∈ s, rel e (F i) := by
  ext i j;simp only [rel_at,Matrix.sum_apply]

omit [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] [CommSemiring R] in
theorem rel_scale {S : Type} [SMul S R] (e : V ≃ I) (z : S)
    (F : Matrix I I R) : rel e (z • F) = z • rel e F := rfl

omit [Fintype V] [Fintype I] in
theorem rel_diagonal (e : V ≃ I) (d : I → R) :
    rel e (diagonal d) = diagonal (fun x => d (e x)) := by
  ext x y;simp only [rel_at,diagonal_apply,e.injective.eq_iff]

omit [Fintype I] in
theorem slot_series (v : V) {E : Type} (s : Finset E) (F : E → Matrix I I R) :
    slot v (∑ i ∈ s, F i) = ∑ i ∈ s, slot v (F i) := by
  ext i j
  simp only [slot_entry,Matrix.sum_apply,Finset.sum_mul]

omit [Fintype I] in
theorem slot_sub (v : V) (F G : Op I) :
    slot v (F-G) = slot v F - slot v G := by
  ext i j
  simp only [slot_entry,Matrix.sub_apply,sub_mul]

omit [Fintype I] in
theorem slot_neg (v : V) (F : Op I) : slot v (-F) = -slot v F := by
  ext i j
  simp only [slot_entry,Matrix.neg_apply,neg_mul]

end Bundle
end HH
