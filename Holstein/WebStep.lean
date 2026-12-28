module

public import Holstein.Web

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}

variable [DecidableEq I]

theorem remove (h : Reach R A i j) (u : i ∈ R a) :
    ∃ k ∈ R a, Reach R (A.erase a) k j := by
  by_contra! q
  let f := flag R (A.erase a) j
  have b : ConstantOn R A f := by
    intro x p s v t w
    by_cases y : x = a
    · subst x
      simp [f,flag,q s v,q t w]
    exact flag_on R _ j x (mem_erase.mpr ⟨y,p⟩) s v t w
  simpa [f,flag,q i u,stay] using h f b

theorem advance (h : Reach R (A \ B) i j) (l : i ≠ j) (p : B ⊆ A) :
    ∃ a ∉ B, i ∈ R a ∧ ∃ k ∈ R a, insert a B ⊆ A ∧ Reach R (A \ insert a B) k j := by
  obtain ⟨a,v,u⟩ := touches h l
  obtain ⟨k,q,g⟩ := remove h u
  obtain ⟨r,s⟩ := mem_sdiff.mp v
  refine ⟨a,s,u,k,q,insert_subset r p,?_⟩
  rwa [show A \ insert a B = (A \ B).erase a by ext; simp; tauto]

end Wall.Web
end HH
