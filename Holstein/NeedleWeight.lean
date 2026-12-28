module

public import Holstein.NeedleUnion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V}


omit [Fintype E] in
theorem original (h : ∀ i ∈ Y, onEdge g A q i = 0) :
    stage g A Y S z q = Shard.raw g A Y S z := by
  have p : (fun i : ↥Y => onEdge g A q i.1) = 0 := funext fun i => h i.1 i.2
  rw [stage,p,Bend.idle,Shard.raw]

theorem unused {U W : Finset E} (d : Disjoint U W) (h : touch g A ⊆ U) :
    stage g A (U ∪ W) S z q = stage g A U S z q * ∏ i ∈ W, dyad g S z i := by
  have b (i : E × Bool) (j : i.1 ∈ W) : endAt g i ∉ A :=
    fun a => disjoint_left.mp d (h (touch_end _ _ a)) j
  have a := separate g A d fun _ _ x i j e => b i j (e ▸ x)
  rw [stage_union g A S z q d a,← pieces,original g A W S z q]
  · exact congrArg (_ * ·) (raw_equal g A W S z fun i j => by simp [b i j])
  intro i j
  exact ite_eq_right (show (g i).1 ∉ A from b (i,false) j)

def priced := stage g A Y S z q * ∏ i ∈ Y, tax g A S z i

def share := priced g A (touch g A) S z q

theorem unchanged : share g A S z 0 = weight g A S z := by
  rw [share,priced,original _ _ _ _ _ _ (by simp [onEdge])]
  rfl

theorem extend_share (v : Valid g S z) (u : touch g A ⊆ Y) :
    share g A S z q = priced g A Y S z q := by
  have d : Disjoint (touch g A) (Y \ touch g A) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have h := unused g A S z q d (Subset.refl _)
  rw [union_sdiff_of_subset u] at h
  have p := Finset.prod_union d (f:=tax g A S z)
  rw [union_sdiff_of_subset u] at p
  have e : (∏ i ∈ Y \ touch g A, dyad g S z i) *
      (∏ i ∈ Y \ touch g A, tax g A S z i) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i a => ?_
    have n : (g i).1 ∉ A := fun w => (mem_sdiff.mp a).2 ((mem_touch ..).mpr (.inl w))
    simp [tax,n,v i]
  rw [share,priced,priced,h,p,mul_mul_mul_comm,e,mul_one]

end Needle
end HH
