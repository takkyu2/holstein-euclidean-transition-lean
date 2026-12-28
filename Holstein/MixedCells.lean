module

public import Holstein.MobTools

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

open Tri Wall.Model
variable {d N L : ℕ} [NeZero L] {c : ℝ} {u : ℝ}


def activities (f : Activities d N L) : Activities d N L := fun u z => mob (f u z)

theorem decompose (v : d ≤ 3) (f : Activities d N L)
    (zero : ∀ u ∈ zone (32*c), ∀ z, f u z ∅ = 1)
    (components : ∀ u ∈ zone (32*c), ∀ z A B, (grid v L).apart A B →
      f u z (A ∪ B) = f u z A * f u z B)
    (support : ∀ u ∈ zone (32*c), ∀ z y C, Same ((grid v L).halo C) z y → f u z C = f u y C)
    (rotate : ∀ u ∈ zone (32*c), ∀ z, f u (turn N ∘ z) = f u z)
    (swap : ∀ u ∈ zone (32*c), ∀ z, f u (flip N ∘ z) = f u z)
    (shift : ∀ u ∈ zone (32*c), ∀ z i, f u (shiftSite i z) univ = f u z univ)
    (size : ∀ u ∈ zone (32*c), ∀ z C, |mob (f u z) C| ≤ Net.dilute^C.card)
    (field : ∀ u ∈ zone (32*c), ∀ t ∈ zone (32*c), ∀ z C,
      |mob (f u z) C-mob (f t z) C| ≤ Net.dilute^C.card * (tolerance c*|u-t|)) :
    Diagram c v (activities f) := by
  refine ⟨fun u i z => ⟨(mob_empty _).trans (zero _ i _),?_,size _ i _⟩,
    field,?_,fun u i z => congrArg mob (rotate u i z),
    fun u i z => congrArg mob (swap u i z),?_⟩
  · intro A B g
    refine mob_factor _ (Disjoint.mono_left ((grid v L).extend _) g)
      (fun a p b q => components u i z _ _ ?_)
    exact Disjoint.mono (biUnion_subset_biUnion_of_subset_left (grid v L).stars p) q g
  · intro u i z y C h
    refine mob_eq (fun b g => support u i z y _ ?_)
    exact fun j a => h j (biUnion_subset_biUnion_of_subset_left (grid v L).stars g a)
  · intro u i z j
    simp only [Net.partition,activities,recover,shift u i z j]

theorem full_log {f : Activities d N L} {v : d ≤ 3}
    (a : Diagram c v (activities f)) (e : u ∈ zone (32*c)) (z : Config d N L) :
    exp (∑ i, remainder v (activities f) u (shiftSite i z)) = f u z univ := by
  rw [a.sum e,exp_log ((grid v L).healthy (a.gas u e z) _).1]
  exact recover _ _

end Gas
end HH
