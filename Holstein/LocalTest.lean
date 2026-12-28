module

public import Holstein.StarEstimate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas
variable {V : Type} [DecidableEq V]

/-- Accuracy required of each of the four entries of a reflected
star. It is independent of the total number of vertices. -/
def accuracy (B r : ℝ) := ((r/(2*B))^196)^2 / 4

theorem accuracy_pos {B r : ℝ} (h : 1 ≤ B) (p : 0 < r) : 0 < accuracy B r := by
  have : 0 < B := zero_lt_one.trans_le h
  unfold accuracy
  positivity

/-- The bound on arbitrary differences uses one cut per outside choice.
Only the entries of a doubled star have to approach a common value. -/
theorem local_test (f : Finset V → ℂ)
    {B r : ℝ} (b : 1 ≤ B) (l : 0 ≤ r) (u : r ≤ 1) {C S : Finset V}
    (p : S ⊆ C) (t : C.card ≤ 196*S.card)
    (test : ∀ A ⊆ C \ S, ∃ (P : Type) (_ : Fintype P) (a : Side P) (w : Finset V → Side P)
        (z : ℂ) (k : V → Bool → Bool → ℂ),
        (∀ T ⊆ S, f (A ∪ T) = pairTrace a (w T)) ∧
        (∀ T ⊆ S, ∀ U ⊆ S, pairTrace (w T) (w U) =
          z * ∏ i ∈ S, k i (bit T i) (bit U i)) ∧
        ‖pairTrace a a‖ ≤ B^C.card ∧ ‖z‖ ≤ B^C.card ∧
        ∀ i ∈ S, ∃ x : ℂ, ∀ j q, ‖k i j q - x‖ ≤ accuracy B r) :
    ‖mob f C‖ ≤ r^C.card := by
  apply subweight f p t l u b
  intro A j
  obtain ⟨P,_,a,w,z,k,e,y,i,v,c⟩ := test A j
  rw [mob_eq e]
  have bp := zero_lt_one.trans_le b
  apply estimate a w S k z y (by positivity) (by positivity) i v
  intro x hx
  obtain ⟨q,s⟩ := c _ hx
  exact cross_bound s

end Fold
end HH
