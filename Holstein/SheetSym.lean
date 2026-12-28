module

public import Holstein.SheetSwapGraph

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
    {A : Finset (Sites d L)} {x : Config d N L} {φ : Sites d L → Bool}


theorem flip_real (S : Trial (some true)) (x : Config d N L) (v : ℝ) (h : keep (some true) x) :
    Shard.real (streets d L) S (Tri.flip N ∘ x) v = Shard.real (streets d L) S x v := by
  have e := Shard.symmetry (streets d L) S x v (Tri.flip N)
    (fun B Y => swapped S (Shard.edge (streets d L) B Y) (fun i => x (owner (streets d L) i.1))
      v (fun i => (h _).resolve_left (by decide))) (fun i j => rfl)
  funext A
  simp only [Shard.real,e]

omit [NeZero L] in
theorem choice (p : Panel d N L a S v) : ρ₀ = none ∨ ρ₀ = some a := by
  cases ρ₀
  · exact .inl rfl
  exact .inr (congrArg some (Eq.symm p.view.choice))

theorem mirror_factor (p : Panel d N L a S v) (x : Config d N L) (h : keep ρ₀ x) :
    localF S v (mirror (Macro.turn a 1) N ∘ x) = localF S v x := by
  have k := choice p
  unfold localF activities formula
  apply congrArg mob
  cases a
  · simpa only [mirror,Macro.turn,Bool.false_eq_true,↓reduceIte,
      ite_eq_right (not_lt.mpr (by norm_num : (-1:ℝ) ≤ 0))] using Shard.half (streets d L) S x v
  rw [mirror,ite_eq_left (show 0 < Macro.turn true 1 by norm_num [Macro.turn])]
  rcases k with rfl|rfl
  · exact Shard.exchange _ _ _ _
  exact flip_real S x v h

omit [NeZero L] in
theorem keep_mirror (o : Option Bool) (z : Config d N L) (w : ℝ) (φ : Sites d L → Bool) :
    keep o (repaint w φ z) ↔ keep o z := by
  have c (i : Tri.Spin N) : (mirror w N i).1 = .sc ↔ i.1 = .sc := by
    rcases i with ⟨b,j⟩
    cases b <;> unfold mirror <;> split <;> simp [Tri.flip,Tri.swap,Tri.turn]
  unfold keep
  apply forall_congr'
  intro i
  unfold repaint
  split <;> simp [c]

end Sheet
end HH
