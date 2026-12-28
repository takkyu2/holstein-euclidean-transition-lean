module

public import Holstein.FaceEstimate
public import Holstein.WebGlue

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}

def plates (z : V → ℝ) :=
  univ.filter fun E : Finset (V × V) => E.Nonempty ∧ ∃ k, E = M.partOf z k

theorem is_plate {z : V → ℝ} : E ∈ M.plates z ↔ E.Nonempty ∧ ∃ k, E = M.partOf z k := by
  simp [plates]

def Proper (E : Finset (V × V)) := E.Nonempty ∧ E ⊆ M.links ∧ M.Joined E

theorem plate_properties {z : V → ℝ} (h : E ∈ M.plates z) :
    M.Proper E ∧ E ⊆ M.bad z := by
  obtain ⟨b,k,rfl⟩ := M.is_plate.mp h
  exact ⟨⟨b,fun _ g => (M.on_part g).1,M.joins _ _⟩,fun _ g => (mem_filter.mp g).1⟩

theorem separated {z : V → ℝ} :
    (M.plates z : Set (Finset (V × V))).PairwiseDisjoint id := by
  intro E t B u h
  obtain ⟨_,r,rfl⟩ := M.is_plate.mp t
  obtain ⟨_,s,rfl⟩ := M.is_plate.mp u
  exact disjoint_left.mpr fun x p q =>
    h (congrArg (M.partOf z) ((mem_filter.mp p).2.symm.trans (mem_filter.mp q).2))

def fee (E : Finset (V × V)) := (9:ℝ)^E.card * exp (-(E.card:ℝ)*100000)
def rate (E : Finset (V × V)) := 100*(E.card:ℝ)

omit [AddCommGroup V] [Fintype V] [DecidableEq V] in
theorem fee_nn (E : Finset (V × V)) : 0 ≤ fee E := by unfold fee;positivity

end Wall.Model
end HH
