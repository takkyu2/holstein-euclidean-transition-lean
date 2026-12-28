module

public import Holstein.LensCovariance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable (S : Trial ρ₀) (v : ℝ) (w : Picks S (Sites d L)) (x : Config d N L)
open Marks

theorem uniform (u : Picks S (Sites d L)) (y : Config d N L)
    (e : ∀ B Y, raw (streets d L) B Y S (observe S v u y) =
      raw (streets d L) B Y S (observe S v w x))
    (h : ∀ i j, roadW S.D (y i) (y j) = roadW S.D (x i) (x j)) :
    marks S v u y = marks S v w x := by
  apply congrArg mob
  funext A
  simp only [value,Shard.weight,Shard.total,tax,toll,dyad,h,e]

theorem turn :
    marks S v w (Tri.turn N ∘ x) = marks S v w x := by
  refine uniform S v w x w _ ?_ ?_
  · intro B Y
    exact half (edge (streets d L) B Y) (x ∘ fun i => owner (streets d L) i.1) v S
      (w ∘ fun i => owner (streets d L) i.1)
  intro i j
  simp only [Function.comp_apply,roadW,Bridge.leading,Tri.both_angles];rfl

theorem names (σ : Equiv.Perm (Fin S.m)) :
    marks S v (Option.map (renumber σ) ∘ w) x = marks S v w x := by
  refine uniform S v w x _ _ ?_ (fun _ _ => rfl)
  intro B Y
  let g := edge (streets d L) B Y
  exact relabel S g (w ∘ fun i => owner (streets d L) i.1)
    (x ∘ fun i => owner (streets d L) i.1) v (renumber σ) id
    (fun _ => full_same S σ _ _ _) (unaltered S g σ)

theorem flip (h : ρ₀ = none ∨ ρ₀ = some true) (k : Sheet.keep ρ₀ x) :
    marks S v (Option.map (swapGroups _) ∘ w) (Tri.flip N ∘ x) = marks S v w x := by
  have q (i) : Retains S v (swapGroups _) (Tri.flip N) (x i) := by
    rcases h with rfl|rfl
    · exact swap_full S _ _ _
    exact Sheet.flip_full S _ ((k i).resolve_left (by decide)) _ _
  refine uniform S v w x _ _ ?_ ?_
  · intro B Y
    let g := edge (streets d L) B Y
    exact relabel S g (w ∘ fun i => owner (streets d L) i.1)
      (x ∘ fun i => owner (streets d L) i.1) v (swapGroups _) (Tri.flip N)
      (fun i => q _) (reverse_groups g S h)
  intro i j
  rcases h with rfl|rfl
  · rcases h₁ : x i with ⟨b,r⟩; rcases h₂ : x j with ⟨z,s⟩
    simp only [Function.comp_apply,h₁,h₂]
    cases b <;> cases z <;> rfl
  rfl

end Lens
end HH
