module

public import Holstein.LensMeter

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable [NeZero N] [NeZero S.m] {b : ℝ} {P : Wall.Dist (Tri.Sample d N L)}
open Z8
open scoped Classical
variable {i j : Sites d L} {w u : Picks S (Sites d L)}

def contrast (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (i j : Sites d L) (N : ℕ)
    (x y : Site (Fin S.m)) : ℝ :=
  meter S v i j N (some x) (some y) - meter S v i j N (some x) none -
    meter S v i j N none (some y) + meter S v i j N none none

theorem low_contrast (p : Law false S v b P) (i j : Sites d L) (x y : Site (Fin S.m)) :
    |contrast S v i j N x y| ≤ 4 * (cap * fade i j) := by
  have f (s t) := abs_le.mp (sample_low p i j s t)
  rw [contrast,abs_le]
  constructor <;> linarith only [f (some x) (some y),f (some x) none,f none (some y),f none none]

theorem high_contrast (p : Law true S v b P) (e : i ≠ j) (x y s t : Site (Fin S.m)) :
    |contrast S v i j N x y - contrast S v i j N s t| ≤ 16 * (cap * fade i j) := by
  have f (β) := abs_le.mp (vary_left p e β x s)
  have g (α) := abs_le.mp (vary_right p e α y t)
  rw [contrast,contrast,abs_le]
  constructor <;> linarith only [f (some y),f none,g (some s),g none]

end Lens
end HH
