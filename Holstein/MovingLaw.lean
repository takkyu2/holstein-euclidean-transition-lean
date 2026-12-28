module

public import Holstein.PasteLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]

def shiftSite (g : V) (x : V → S) : V → S := fun v => x (g+v)

def shiftSet (g : V) (A : Finset V) : Finset V := A.map (Equiv.addLeft g).toEmbedding

def shiftLaw (g : V) (p : Dist (V → S)) := p.push (shiftSite g)

omit [Fintype V] [DecidableEq V] in
theorem mem_shift (g i : V) (A : Finset V) : i ∈ shiftSet g A ↔ i-g ∈ A := by
  rw [shiftSet,Finset.mem_map]
  simp only [Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,b,rfl⟩;simpa using b
  · exact fun h => ⟨_,h,by change g+(i-g)=i; abel⟩

theorem cover (A : Finset V) (v : V) :
    (∑ g, if v ∈ shiftSet g A then (1:ℝ) else 0) = A.card := by
  let e : Equiv.Perm V := ⟨fun g => v-g,fun g => v-g,
    fun g => sub_sub_cancel _ _,fun g => sub_sub_cancel _ _⟩
  rw [show (A.card:ℝ) = ∑ g, if g ∈ A then (1:ℝ) else 0 by simp]
  exact Fintype.sum_equiv e _ _ fun g =>
    if_congr (mem_shift g v A) rfl rfl

omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem shifted_same (g : V) (A : Finset V) (x y : V → S) :
    Same A (shiftSite g x) (shiftSite g y) ↔ Same (shiftSet g A) x y := by
  constructor
  · intro h i hi
    obtain ⟨u,a,rfl⟩ := Finset.mem_map.mp hi
    exact h u a
  · exact fun h u hu => h _ (Finset.mem_map.mpr ⟨u,hu,rfl⟩)

theorem shift_entropy (g : V) (A : Finset V) (p : Dist (V → S)) :
    info (shiftLaw g p) A = info p (shiftSet g A) := by
  rw [info,shiftLaw,Dist.pushed,info]
  refine p.eq fun x _ => ?_
  have a : (fun y => Same A (shiftSite g x) (shiftSite g y)) = Same (shiftSet g A) x :=
    funext fun y => propext (shifted_same g A x y)
  rw [cyl,cyl,Dist.push_prob,a]

theorem shift_shearer (p : Dist (V → S)) (A : Finset V) :
    A.card * info p univ ≤ ∑ g, info (shiftLaw g p) A := by
  simp only [shift_entropy]
  exact shearer p (fun g => shiftSet g A) (cover A)

end Wall
end HH
