module

public import Holstein.ShardTouch

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) {U W : Finset E}
variable [Fintype E] {B : Finset V}


def basic (D : Book ρ₀) (z : V → Sew.Tag) (i : E) :=
  Replica.gain D true (z (g i).1) (z (g i).2)

def tax (i : E) : ℂ :=
  if (g i).1 ∈ A then (exp (-basic g S.D z i) : ℝ) else (dyad g S z i)⁻¹

def total := raw g A Y S z * ∏ i ∈ Y, tax g A S z i

def weight := total g A (touch g A) S z

def Valid := ∀ i, dyad g S z i ≠ 0

theorem zero : weight g ∅ S z = 1 := by
  have y : touch g ∅ = ∅ := by simp [touch]
  rw [weight,y,total,raw_empty,prod_empty,mul_one]

theorem extend (v : Valid g S z) (u : touch g A ⊆ Y) :
    weight g A S z = total g A Y S z := by
  have d : Disjoint (touch g A) (Y \ touch g A) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have h := extra g A S z d (Subset.refl _)
  rw [union_sdiff_of_subset u] at h
  have p := Finset.prod_union d (f:=tax g A S z)
  rw [union_sdiff_of_subset u] at p
  have e : (∏ i ∈ Y \ touch g A, dyad g S z i) *
      (∏ i ∈ Y \ touch g A, tax g A S z i) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i a => ?_
    have n : (g i).1 ∉ A := fun w => (mem_sdiff.mp a).2 ((mem_touch ..).mpr (.inl w))
    simp [tax,n,v i]
  rw [weight,total,total,h,p,mul_mul_mul_comm,e,mul_one]

end Shard
end HH
