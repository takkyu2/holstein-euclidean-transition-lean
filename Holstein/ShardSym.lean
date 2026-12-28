module

public import Holstein.ShardAnalytic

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
variable (S : Trial ρ₀) {N : ℕ} (x : V → Tri.Spin N)


variable [Fintype E]

theorem symmetry (u : ℂ) (p : Tri.Spin N → Tri.Spin N)
    (r : ∀ B Y, raw g B Y S (tone S (p ∘ x) u) = raw g B Y S (tone S x u))
    (d : ∀ a b, Period.roadW S.D (p a) (p b) = Period.roadW S.D a b) :
    mark g S (p ∘ x) u = mark g S x u := by
  funext A
  simp only [mark,weight,total,tax,toll,Function.comp_apply,d,dyad,r]

theorem half (u : ℝ) : real g S (Tri.turn N ∘ x) u = real g S x u := by
  have d (a b : Tri.Spin N) :
      Period.roadW S.D (Tri.turn N a) (Tri.turn N b) = Period.roadW S.D a b := by
    simp only [Period.roadW,Bridge.leading,Tri.both_angles];rfl
  have r := symmetry g S x u (Tri.turn N)
    (fun B Y => Marks.graph_turn S (edge g B Y) (fun v => x (owner g v.1)) u) d
  funext A
  simp only [real,r]

theorem exchange (S : Run) (x : V → Tri.Spin N) (u : ℝ) : real g S (Tri.flip N ∘ x) u = real g S x u := by
  have d (a b : Tri.Spin N) :
      Period.roadW S.D (Tri.flip N a) (Tri.flip N b) = Period.roadW S.D a b := by
    rcases a with ⟨a,i⟩;rcases b with ⟨b,j⟩
    cases a <;> cases b <;> rfl
  have r := symmetry g S x u (Tri.flip N)
    (fun B Y => Marks.graph_flip S (edge g B Y) (fun v => x (owner g v.1)) u) d
  funext A
  simp only [real,r]

theorem blank (u : ℝ) : real g S x u ∅ = 1 := by
  simp only [real,mark,zero,Complex.one_re]

theorem parts (u : ℝ) {B : Finset V} (h : Disjoint (touch g A) (touch g B)) :
    real g S x u (A ∪ B) = real g S x u A * real g S x u B := by
  rw [← Complex.ofReal_inj,Complex.ofReal_mul,real_eq,real_eq,real_eq]
  exact components _ _ _ _ h

end Shard
end HH
