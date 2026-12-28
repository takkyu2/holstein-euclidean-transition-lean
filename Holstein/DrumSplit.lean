module

public import Holstein.DrumIdle

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Sea Melt
variable {L b : ℕ} [NeZero L] {x y z : Sites 2 L} {G F : Glow.Field 2 L}
    {R : Glow.Field 2 L → ℝ} {k τ : ℝ} {A B I T : Finset (Roads 2 L)}
    {C M X Y : Finset (Sites 2 L)}

open Deck Gas
open scoped Classical
variable {j₃ : 2 ≤ 3} {f : Sites 2 L → ℝ} {Q : Finset (Sites 2 L)} {p : ℝ}
    {w₀ : (Roads 2 L → ℝ) → Finset (Sites 2 L) → ℝ}

def linked (j : 2 ≤ 3) (X : Finset (Sites 2 L)) (x y : Sites 2 L) :=
  Wall.Web.Reach (grid j L).stars X x y

def penalty (j : 2 ≤ 3) (X : Finset (Sites 2 L)) (x y : Sites 2 L) : ℝ≥0∞ :=
  if linked j X x y then 2 else 0

theorem rotate_set (v : C ⊆ X) (a : ¬linked j₃ X x y) (s : x ∈ C) :
    ∃ f : Sites 2 L → ℝ, f x - f y = π ∧ (∀ z ∉ C, f z = 0) ∧
      ∀ e ∈ inside C, grad f e = 0 := by
  unfold linked Wall.Web.Reach at a
  push Not at a
  obtain ⟨g,p,d⟩ := a
  let f := fun z => if z ∈ C ∧ g z = g x then π else 0
  refine ⟨f,by simp [f,s,d.symm],fun z t => by simp [f,t],?_⟩
  intro i t
  obtain ⟨h,k⟩ := interior.mp t
  have e := p _ (v h) _ ((grid j₃ L).center _) _ (Shard.adjacent j₃ i)
  change f (streets 2 L i).1 - f (streets 2 L i).2 = 0
  simp [f,h,k,e]

theorem frozen_bond (t : ∀ e ∈ A, grad f e = 0) (τ : ℝ) (G : Glow.Field 2 L) :
    Deck.bond τ A (G+grad f) = Deck.bond τ A G := by
  unfold Deck.bond Deck.score
  refine congrArg Rail.pos (sum_congr rfl fun i h => ?_)
  rw [PiLp.add_apply,t i h,add_zero]

variable (p₁ : Panel b τ R M C A (inside C))

include p₁

theorem rotate_split (u : f x-f y = π ∨ f x-f y = -π) (t : ∀ z ∉ C, f z = 0)
    (a : ∀ e ∈ inside C, grad f e = 0) :
    Deck.total τ R (A ∪ inside C) (Wave.defect (pitch 0 x y)) 0 =
    Deck.total τ R A (Wave.defect (pitch 0 x y)) 0 * Deck.mass τ (inside C) 0 := by
  have d := idle_grad p₁.plain t
  have y₁ (F) : integrand τ R (A ∪ inside C) 1 F =
      integrand τ R A 1 F * Deck.bond τ (inside C) F := by
    rw [integrand,bond_union p₁.apart,integrand,mul_assoc]
  have e (F) : integrand τ R (A ∪ inside C) 1 (F+grad f) = integrand τ R (A ∪ inside C) 1 F := by
    rw [y₁,y₁,d,frozen_bond a]
  rw [idle_total p₁.frame.smooth.cont p₁.frame.smooth.cyclic τ u e,
    idle_total p₁.frame.smooth.cont p₁.frame.smooth.cyclic τ u d,p₁.full]

theorem exact_split (v : C ⊆ X) (a : ¬linked j₃ X x y) :
    Deck.total τ R (A ∪ inside C) (Wave.defect (pitch 0 x y)) 0 =
    Deck.total τ R A (Wave.defect (pitch 0 x y)) 0 * Deck.mass τ (inside C) 0 := by
  by_cases c : x ∈ C
  · obtain ⟨f,h,t,w⟩ := rotate_set v a c
    exact rotate_split p₁ (Or.inl h) t w
  by_cases d : y ∈ C
  · have i : ¬linked j₃ X y x := fun h => a (Wall.Web.Reach.rev h)
    obtain ⟨f,h,t,w⟩ := rotate_set v i d
    exact rotate_split p₁ (Or.inr (by linarith only [h])) t w
  exact p₁.split (Wave.defect_cont _) (angle_idle (pitch_zero x y) c d) _

theorem split_cost (v : C ⊆ X) (j : 2 ≤ 3) (x y : Sites 2 L) :
    Deck.total τ R A (Wave.defect (pitch 0 x y)) 0 * Deck.mass τ (inside C) 0 ≤
    Deck.total τ R (A ∪ inside C) (Wave.defect (pitch 0 x y)) 0 +
      penalty j X x y * Deck.total τ R (A ∪ inside C) 1 0 := by
  by_cases d : linked j X x y
  · rw [penalty,ite_eq_left d,p₁.full,← mul_assoc]
    exact le_add_left (mul_le_mul_of_nonneg_right (angle_bound p₁.frame.smooth.cont ..) bot_le)
  rw [exact_split p₁ v d]
  exact le_self_add

end Drum
end HH
