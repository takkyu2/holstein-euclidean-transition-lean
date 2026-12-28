module

public import Holstein.BoughDraw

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
variable [Fintype E] {B : Finset V}

theorem trim_draw (d : Disjoint (touch g A) (touch g B)) :
    draw g (A ∪ B) (touch g A) S z q = draw g A (touch g A) S z q := by
  apply draw_equal
  intro i h
  simp only [mem_union]
  exact or_iff_left fun e => disjoint_left.mp d h (touch_end _ _ e)

theorem parts (d : Disjoint (touch g A) (touch g B)) :
    draw g (A ∪ B) (touch g (A ∪ B)) S z q = draw g A (touch g A) S z q * draw g B (touch g B) S z q := by
  have p : Disjoint (keys g (A ∪ B) (touch g A)) (keys g (A ∪ B) (touch g B)) := by
    refine separate _ _ d fun i u a j k e => ?_
    rcases mem_union.mp a with b|b
    · exact disjoint_left.mp d (touch_end g A (i:=j) (e ▸ b)) k
    exact disjoint_left.mp d u (touch_end g B b)
  have r := trim_draw g B S z q d.symm
  rw [union_comm B A] at r
  rw [touch_add,draw_union _ _ _ _ _ d p,trim_draw _ _ _ _ _ d,r]

variable [Fintype V]
theorem whole_entry (h : Covers g) :
    draw g univ univ S z q = Bend.entry S g q z := by
  let d : E ≃ ↥(univ : Finset E) := ⟨fun i => ⟨i,mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have f (i : E) : Bend.Aligned (Shard.embed g h) (g i) (edge g univ univ (d i))
      (q i) (q (d i).1) := by
    refine Or.inl ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),rfl⟩ <;>
      simp [edge,pin,key,endAt,d] <;> rfl
  rw [draw,Bend.rename S _ d f];rfl

end Bough
end HH
