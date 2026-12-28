module

public import Holstein.SewSize

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}
variable {E F : Type} [Fintype E] [Fintype F]


omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype E] [Fintype F] in
theorem move_simple (e : V ≃ W) (d : E ≃ F) {g : F → Arc W} (a : distinct g) :
    distinct (pullArcs e d g) := by
  intro i j x y
  simp only [pullArcs,e.symm.injective.eq_iff] at x y
  exact d.injective (a _ _ x y)

def Library (n : ℕ) (D : Book ρ₀) (B ε : ℝ) (m : ℕ) (p : ℝ × ℕ) :=
  ∀ i j : Fin (n+1), ∀ g : Catalogue n (Fin i.val) (Fin j.val),
    Ready D m p.2 p.1 B ε g.val

theorem library (n : ℕ) (D : Book ρ₀) {B ε : ℝ} (b : 0 ≤ B) (v : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ p in stages, Library n D B ε m p := by
  simp only [Library,eventually_all]
  exact fun i j g => Relay.block D g.property.1 b v

theorem universal (n : ℕ) (D : Book ρ₀) {B ε : ℝ} (b : 0 ≤ B) (v : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ p in stages, Uniform ⟨D,m,p.2,p.1⟩ n B ε := by
  filter_upwards [library n D b v] with m a
  filter_upwards [a] with p h V E _ _ _ i j g q k
  let e := (Fintype.equivFin V).symm
  let d := (Fintype.equivFin E).symm
  have h' : Limited n (pullArcs e d g) := fun x => k (d x)
  exact move_ready e d g (h ⟨_,Nat.lt_succ_of_le i⟩ ⟨_,Nat.lt_succ_of_le j⟩
    ⟨_,move_simple e d q,h'⟩)

end Sew
end HH
