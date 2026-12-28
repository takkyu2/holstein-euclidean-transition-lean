module

public import Holstein.CrestPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}

def returns (b : ℕ) (τ : ℝ) (R : Glow.Field d L → ℝ)
    (M : Finset (Sites d L)) (I T : Finset (Roads d L))
    (G : Glow.Field d L) (x : Sites d L) :=
  marks τ (optionAt I T ∅) G * reward b (Arc.strength τ) (crowd M T)
    (centers (optionAt I T ∅) G) (coolOff τ R I T) x

def surcharge (b : ℕ) (τ : ℝ) (R : Glow.Field d L → ℝ)
    (M : Finset (Sites d L)) (I : Finset (Roads d L))
    (G : Glow.Field d L) (x : Sites d L) :=
  ∑ C ∈ univ.erase ∅, Flip.price b M x C * (2^(foot C).card *
    ∑ T ∈ Iᶜ.powerset, sliceAt τ R (optionAt I T C) 1 0 G)

theorem returns_le (h : Rule b τ) (a : bounded G) (R : Glow.Field d L → ℝ)
    (M : Finset (Sites d L)) (I : Finset (Roads d L)) (x : Sites d L) :
    ∑ T ∈ Iᶜ.powerset, returns b τ R M I T G x ≤ surcharge b τ R M I G x := by
  unfold returns reward
  simp_rw [mul_sum]
  unfold surcharge
  rw [sum_comm]
  refine sum_le_sum fun C _ => ?_
  refine (sum_le_sum (fun T v => ticket h (mem_powerset.mp v) a R M C x)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (project Iᶜ (foot C)
    (fun T => sliceAt τ R (optionAt I T C) 1 0 G)) bot_le

end Crest
end HH
