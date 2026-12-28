module

public import Holstein.FlipDetach

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}

def count (C A : Finset (Sites d L)) := (A ∩ C).card

def coreField (A : Finset (Sites d L)) (G : Glow.Field d L) (σ : Roads d L → Bool) :=
  limitTo (foot A) (polar G σ)

def Sound (b : ℕ) (k : ℝ) (C : Finset (Sites d L)) (U : Glow.Field d L → ℝ) :=
  ∀ Y l, Plan k Y l → C ⊆ cores Y l → Seed (regions Y l) (unit b) k U

structure Scene (b : ℕ) (k : ℝ) (C : Finset (Sites d L)) (G : Glow.Field d L)
    (U : Glow.Field d L → ℝ) (V : Finset (Sites d L) → Glow.Field d L → ℝ) : Prop where
  par : Params d L b k
  held : G ∈ spanOn (foot C)
  small : ∀ i, |G i| ≤ π
  start : Sound b k C U
  after : ∀ A, Sound b k C (V A)
  flaw : ∀ A σ z, Wave.flaw k (V A) (z-coreField A G σ) - Wave.flaw k U z ≤
    Trunk.rate b * count C A

omit [NeZero L] in
theorem count_bound (h : A ⊆ sites C q) :
    A.card ≤ Loop.bulk (Loop.trim q A) + count C A := by
  have v : A ⊆ Loop.marks (Loop.trim q A) ∪ (A ∩ C) := by
    intro x g
    rcases mem_union.mp (h g) with i|i
    · exact mem_union_right _ (mem_inter.mpr ⟨g,i⟩)
    exact mem_union_left _ (by simpa [Loop.marks,Loop.trim_at,g] using i)
  exact (card_le_card v).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (Loop.marks_card _) _))

omit [NeZero L] in
theorem core_norm (j : d ≤ 3) (h : G ∈ spanOn (foot C)) (e : ∀ i, |G i| ≤ π)
    (A : Finset (Sites d L)) (σ : Roads d L → Bool) :
    ‖coreField A G σ‖^2 ≤ 48*count C A := by
  have t : coreField A G σ = limitTo (foot (A ∩ C)) (polar G σ) := by
    ext i
    by_cases w : i.1 ∈ C
    · simp [coreField,limitTo,vec_eval,foot,w]
    have p := on_iff.mp h i (by simp [foot,w])
    simp [coreField,limitTo,vec_eval,foot,w,polar,p]
  rw [t,part_sq]
  have u (i) : (polar G σ i)^2 ≤ 16 := by
    rw [← sq_abs,polar_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((e _).trans pi_le_four) 2).trans (by norm_num)
  refine (sum_le_sum fun i _ => u i).trans ?_
  rw [sum_const,nsmul_eq_mul,foot,card_product,card_univ,Fintype.card_fin,count,Nat.cast_mul]
  have g : (d:ℝ) ≤ 3 := by exact_mod_cast j
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) (A ∩ C).card)]

end Flip
end HH
