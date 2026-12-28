module

public import Holstein.ShardEmpty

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


def touch := univ.filter fun e => (g e).1 ∈ A ∨ (g e).2 ∈ A

omit [DecidableEq E] in
@[simp] theorem mem_touch {i : E} : i ∈ touch g A ↔ (g i).1 ∈ A ∨ (g i).2 ∈ A := by
  simp [touch]

omit [DecidableEq E] in
theorem touch_end {i : E × Bool} (h : endAt g i ∈ A) : i.1 ∈ touch g A := by
  rw [mem_touch]
  unfold endAt at h;split at h <;> tauto

omit [DecidableEq E] in
theorem touch_sub {A B : Finset V} (a : A ⊆ B) : touch g A ⊆ touch g B := by
  intro i h
  exact (mem_touch ..).mpr (((mem_touch ..).mp h).imp (@a _) (@a _))

theorem touch_add (B : Finset V) : touch g (A ∪ B) = touch g A ∪ touch g B := by
  ext i;simp only [mem_touch,mem_union];tauto

theorem restrict (d : Disjoint (touch g A) (touch g B)) :
    raw g (A ∪ B) (touch g A) S z = raw g A (touch g A) S z := by
  apply raw_equal
  intro i h
  simp only [mem_union]
  exact or_iff_left fun e => disjoint_left.mp d h (touch_end _ _ e)

theorem extra {U W : Finset E} (d : Disjoint U W) (h : touch g A ⊆ U) :
    raw g A (U ∪ W) S z = raw g A U S z * ∏ i ∈ W, dyad g S z i := by
  have b (i : E × Bool) (j : i.1 ∈ W) : endAt g i ∉ A :=
    fun a => disjoint_left.mp d (h (touch_end _ _ a)) j
  have a := separate g A d fun _ _ x i j e => b i j (e ▸ x)
  rw [raw_union g A S z d a,← pieces]
  exact congrArg (_ * ·) (raw_equal g A W S z fun i j => by simp [b i j])

end Shard
end HH
