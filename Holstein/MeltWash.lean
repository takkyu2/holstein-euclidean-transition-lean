module

public import Holstein.MeltSound

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

def crowd (M : Finset (Sites d L)) (T : Finset (Roads d L)) :=
  M ∪ T.image Prod.fst

def release (I T : Finset (Roads d L)) (C : Finset (Sites d L)) :=
  optionAt I (T \ foot C) C

def coolOff (τ : ℝ) (R : Glow.Field d L → ℝ) (I T : Finset (Roads d L)) (C : Finset (Sites d L)) :=
  energy τ R (release I T C)

section
omit [NeZero L]

theorem held (j : I ⊆ foot M) (T : Finset (Roads d L)) (G : Glow.Field d L) :
    centers (optionAt I T ∅) G ∈ spanOn (foot (crowd M T)) := by
  intro i w
  have a : i ∉ I := fun t => w (mem_product.mpr
    ⟨mem_union_left _ (mem_product.mp (j t)).1,mem_univ _⟩)
  have v : i ∉ T := fun t => w (mem_product.mpr
    ⟨mem_union_right _ (mem_image_of_mem Prod.fst t),mem_univ _⟩)
  simp [centers,vec_eval,optionAt,a,v,choose]

theorem reset (I T : Finset (Roads d L)) (C : Finset (Sites d L)) (G : Glow.Field d L) :
    wipe C (centers (optionAt I T ∅) G) = centers (release I T C) G := by
  ext i
  by_cases a : i.1 ∈ C <;> by_cases v : i ∈ I <;>
    simp [wipe,centers,release,optionAt,limitTo,vec_eval,foot,v,a,choose]

theorem bound_centers (a : bounded G) (p : Roads d L → Mode) :
    ∀ i, |centers p G i| ≤ π := by
  intro i
  rw [centers,vec_eval]
  cases p i <;> simp [choose,pi_pos.le,a i]

end

end Melt
end HH
