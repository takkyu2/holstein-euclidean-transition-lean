module

public import Holstein.ShardParts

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


def Covers := ∀ v : V, ∃ i, (g i).1 = v

variable [Fintype V]
def embed (h : Covers g) : V ≃ ↥(keys g univ univ) where
  toFun v := ⟨.inl v,by
    obtain ⟨i,p⟩ := h v
    exact (mem_keys ..).mpr ⟨i,mem_univ _,false,by simp [key,endAt,p]⟩⟩
  invFun i := owner g i.1
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    change Sum.inl (owner g i.1) = i.1
    obtain ⟨u,_,b,t⟩ := (mem_keys ..).mp i.2
    rw [← t,root];simp [key]

theorem whole (h : Covers g) :
    raw g univ univ S z = Sew.read S g z := by
  let d : E ≃ ↥(univ : Finset E) := ⟨fun i => ⟨i,mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have f (i : E) : Match (embed g h) (g i) (edge g univ univ (d i)) := by
    change Match _ _ (edge g univ univ ⟨i,mem_univ _⟩)
    refine Or.inl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> simp [edge,pin,key,endAt] <;> rfl
  rw [raw,read_name S _ d _ f];rfl

theorem full (h : Covers g) :
    weight g univ S z = Sew.read S g z * (exp (- ∑ i, basic g S.D z i) : ℝ) := by
  have a : touch g univ = univ := by simp [touch]
  rw [weight,a,total,whole _ _ _ h,← sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod]
  simp [tax]

end Shard
end HH
