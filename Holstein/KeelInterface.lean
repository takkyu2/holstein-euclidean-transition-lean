module

public import Holstein.KeelBoundaries

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable [NeZero S.m] (s : Scene j N L b τ p S v)
variable {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical
variable {M : Wall.Model (Sites d L) (Tri.Spin N)}

def Interface (j : d ≤ 3) (N L b : ℕ) [NeZero L] (τ p : ℝ) (S : Trial ρ₀) (v : ℝ) :=
  Canopy.Thin (mass (L:=L) j N τ p S v)
    (fun i => Deck.edgeSet (dark ρ₀ i.1)) (100000*Trunk.rate b)

include s in
theorem Scene.interface (m : Marginal S v P) (a : M.col = Prod.fst)
    (w : M.dirs = axes d L) (r : M.Sparse ∅ (S.D.c/10) P)
    (h : 10000000*Trunk.rate b ≤ S.D.c) : Interface j N L b τ p S v := by
  have l := Trunk.rate_min b
  refine (s.splits m a r).project ((M.axis_count w).trans j) (by linarith) (by linarith) ?_
  intro i x t
  obtain ⟨z,y⟩ := (mem_filter.mp t).2
  have g : Period.shift z ∈ M.dirs := w ▸ mem_image_of_mem _ (mem_univ z)
  refine ⟨_,g,mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,g⟩,?_⟩⟩
  change i.1 x ≠ i.1 (x + Period.shift z)
  intro q
  exact y (by simp [dark,q])

omit [NeZero L] in
theorem bright (a : Sites d L → Color) : dark (some true) a = ∅ := by
  simp [dark,Port.face]

theorem planar (j : d ≤ 3) (N L b : ℕ) [NeZero L] (τ p : ℝ)
    (S : Trial (some true)) (v : ℝ) : Interface j N L b τ p S v := by
  intro C
  by_cases h : C = ∅
  · simp [h,Rail.pos]
  simp [bright,Deck.edgeSet,h]

end Keel
end HH
