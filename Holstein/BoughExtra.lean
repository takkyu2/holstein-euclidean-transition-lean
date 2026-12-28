module

public import Holstein.BoughRaw
public import Holstein.BoughStar

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V} (x : E → ℝ)

theorem extra (d : Disjoint U W) (h : touch g A ⊆ U) (s : ∀ i ∈ W, q i = 0) :
    draw g A (U ∪ W) S z q = draw g A U S z q * ∏ i ∈ W, dyad g S z i := by
  have b (i : E × Bool) (j : i.1 ∈ W) : endAt g i ∉ A :=
    fun a => disjoint_left.mp d (h (touch_end _ _ a)) j
  have a := separate g A d fun _ _ x i j e => b i j (e ▸ x)
  rw [draw_union g A S z q d a,← Shard.pieces,blank _ _ _ _ _ _ s]
  exact congrArg (_ * ·) (raw_equal g A W S z fun i j => by simp [b i j])

def fee (t : E → ℂ) (i : E) := if i ∈ touch g A then t i else (dyad g S z i)⁻¹

theorem restore (v : Valid g S z) (u : touch g A ⊆ Y) (t : E → ℂ)
    (s : ∀ i ∈ Y \ touch g A, q i = 0) :
    draw g A (touch g A) S z q * (∏ i ∈ touch g A, t i) =
      draw g A Y S z q * ∏ i ∈ Y, fee g A S z t i := by
  have d : Disjoint (touch g A) (Y \ touch g A) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have h := extra g A S z q d (Subset.refl _) s
  rw [union_sdiff_of_subset u] at h
  have p := prod_union d (f:=fee g A S z t)
  rw [union_sdiff_of_subset u] at p
  have e : (∏ i ∈ Y \ touch g A, dyad g S z i) *
      (∏ i ∈ Y \ touch g A, fee g A S z t i) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i a => ?_
    rw [fee,ite_eq_right (mem_sdiff.mp a).2,mul_inv_cancel₀ (v i)]
  rw [h,p,mul_mul_mul_comm,e,mul_one]
  exact congrArg (_ * ·) (prod_congr rfl fun i a => (ite_eq_left a).symm)

end Bough
end HH
