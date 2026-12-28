module

public import Holstein.MeltMeas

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

def optionAt (I T : Finset (Roads d L)) (C : Finset (Sites d L)) (i : Roads d L) : Mode :=
  if i ∈ I then (if i.1 ∈ C then fixed else hole) else (if i ∈ T then wet else dry)

def chargeAt (τ : ℝ) (I : Finset (Roads d L)) (F : Glow.Field d L) :=
  ∏ i ∈ Iᶜ, Rail.pos (-(τ^2)*Arc.cost (F i))

def constant (τ : ℝ) (I : Finset (Roads d L)) :=
  emptyMass τ ^ I.card * normal τ ^ Iᶜ.card

def absent (τ : ℝ) (I : Finset (Roads d L)) (C : Finset (Sites d L)) (F : Glow.Field d L) :=
  ∏ i ∈ I, mixed τ (if i.1 ∈ C then fixed else hole) (F i)

section
omit [NeZero L]

theorem constant_pos (h : 0 < τ) (g : 0 < Arc.strength τ) (I : Finset (Roads d L)) :
    0 < constant τ I := pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (empty_pos g).ne')
      (pow_ne_zero _ (normal_pos h).ne'))

theorem constant_finite (τ : ℝ) (I : Finset (Roads d L)) : constant τ I ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (empty_finite _)) (ENNReal.pow_ne_top (normal_finite _))

theorem blend_split (h : T ⊆ Iᶜ) (τ : ℝ) (C : Finset (Sites d L)) (F : Glow.Field d L) :
    blend τ (optionAt I T C) F =
      absent τ I C F * ((∏ i ∈ T, mixed τ wet (F i)) * ∏ i ∈ Iᶜ \ T, mixed τ dry (F i)) := by
  let w := fun i => mixed τ (optionAt I T C i) (F i)
  rw [blend,← prod_mul_prod_compl I,← prod_sdiff (f:=w) h,mul_comm (∏ i ∈ Iᶜ \ T, w i)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i e => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun i e => ?_) (prod_congr rfl fun i e => ?_))
  · simp [optionAt,e]
  · simp [w,optionAt,e,mem_compl.mp (h e)]
  simp [w,optionAt,mem_compl.mp (mem_sdiff.mp e).1,(mem_sdiff.mp e).2]

end

end Melt
end HH
