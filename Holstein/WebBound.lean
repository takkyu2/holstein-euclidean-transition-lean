module

public import Holstein.WebStep

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}
variable {X : Type} [Fintype X] {p : Dist X} {live : X → Finset I} {cost : I → ℝ}
variable [Fintype I] [DecidableEq I]

def Sparse (p : Dist X) (live : X → Finset I) (cost : I → ℝ) :=
  ∀ B, p.prob (fun x => B ⊆ live x) ≤ ∏ a ∈ B, cost a

def liable (R : I → Finset V) (live : X → Finset I) (j : V) (B : Finset I) (i : V) (x : X) :=
  B ⊆ live x ∧ Reach R (live x \ B) i j

def touch (R : I → Finset V) (i : V) :=
  univ.filter fun a => i ∈ R a

theorem one_step (p : Dist X) (live : X → Finset I) (R : I → Finset V) (B : Finset I)
    (l : i ≠ j) :
    p.prob (liable R live j B i) ≤
      ∑ a ∈ touch R i \ B, ∑ k ∈ R a, p.prob (liable R live j (insert a B) k) := by
  let Q (a : I) (x : X) := ∃ k ∈ R a, liable R live j (insert a B) k x
  refine (p.cover (touch R i \ B) Q (fun x _ h => ?_)).trans ?_
  · obtain ⟨a,s,u,k,r,g,y⟩ := advance h.2 l h.1
    exact ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,s⟩,k,r,g,y⟩
  exact sum_le_sum fun a _ => p.cover (R a) (liable R live j (insert a B)) fun _ _ h => h

end Wall.Web
end HH
