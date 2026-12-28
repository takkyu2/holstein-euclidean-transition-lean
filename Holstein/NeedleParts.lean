module

public import Holstein.NeedleWeight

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


theorem trim_stage (d : Disjoint (touch g A) (touch g B)) :
    stage g (A ∪ B) (touch g A) S z q = stage g A (touch g A) S z q := by
  apply stage_equal
  intro i h
  simp only [mem_union]
  exact or_iff_left fun e => disjoint_left.mp d h (touch_end _ _ e)

theorem parts (d : Disjoint (touch g A) (touch g B)) :
    share g (A ∪ B) S z q = share g A S z q * share g B S z q := by
  have p : Disjoint (keys g (A ∪ B) (touch g A)) (keys g (A ∪ B) (touch g B)) := by
    refine separate _ _ d fun i u a j k e => ?_
    rcases mem_union.mp a with b|b
    · exact disjoint_left.mp d (touch_end g A (i:=j) (e ▸ b)) k
    exact disjoint_left.mp d u (touch_end g B b)
  have r := trim_stage g B S z q d.symm
  have y := trim_tax g B S z d.symm
  rw [union_comm B A] at r y
  rw [share,share,share,touch_add,priced,priced,priced,stage_union _ _ _ _ _ d p,
    trim_stage _ _ _ _ _ d,r,prod_union d,trim_tax _ _ _ _ d,y,mul_mul_mul_comm]

variable [Fintype V]
theorem whole_entry (h : Covers g) :
    stage g univ univ S z q = Bend.entry S g q z := by
  let d : E ≃ ↥(univ : Finset E) := ⟨fun i => ⟨i,mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have f (i : E) : Bend.Aligned (Shard.embed g h) (g i) (edge g univ univ (d i))
      (q i) (onEdge g univ q (d i).1) := by
    refine Or.inl ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),by simp [onEdge,d]⟩ <;>
      simp [edge,pin,key,endAt,d] <;> rfl
  rw [stage,Bend.rename S _ d f];rfl

theorem full_entry (h : Covers g) :
    share g univ S z q = Bend.entry S g q z * (exp (- ∑ i, basic g S.D z i) : ℝ) := by
  have a : touch g univ = univ := by simp [touch]
  rw [share,a,priced,whole_entry _ _ _ _ h,← sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod]
  simp [tax]

end Needle
end HH
