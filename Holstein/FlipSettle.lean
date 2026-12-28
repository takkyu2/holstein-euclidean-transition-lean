module

public import Holstein.FlipPrice
public import Holstein.FlipRebate

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L}
    {k : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U : Glow.Field d L → ℝ} {V : Finset (Sites d L) → Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}

theorem grant_bound (j : d ≤ 3) (b : ℕ) (k : ℝ) (C : Finset (Sites d L))
    (G : Glow.Field d L) (V : Finset (Sites d L) → Glow.Field d L → ℝ)
    (x : Sites d L) (A : Finset (Sites d L)) :
    (∑' t, grant b k C G V x A t) ≤
      price b C x A * bare k (V A) (wipe A G) 1 0 := by
  let p := pos (18 + 4300*Trunk.rate b*count C A - fare x A - Trunk.rate b*A.card)
  let f := atom k (V A) (wipe A G) 1 0
  let w := fun y : Block A × Sample d L => p * pos (-(Loop.bulk y.1.val:ℝ))*f y.2
  have h (s : Sample d L) : grant b k C G V x A s ≤ w (extract A s) :=
    mul_le_mul_of_nonneg_right (prize_le b C x A s.1) bot_le
  refine ((tsum_le_tsum h).trans (tsum_comp_le_tsum_of_injective (extract_inj A) w)).trans ?_
  rw [tsum_prod']
  simp only [w,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (block_sum j A) bot_le).trans_eq ?_) bot_le
  unfold p price
  rw [← pos_add]
  congr 1;ring

def fine (b : ℕ) (k : ℝ) (C : Finset (Sites d L)) (G : Glow.Field d L)
    (U : Glow.Field d L → ℝ) (V : Finset (Sites d L) → Glow.Field d L → ℝ)
    (x : Sites d L) (s : Sample d L) :=
  ∑ A, debitAt b k C G U V x A s

def reward (b : ℕ) (k : ℝ) (C : Finset (Sites d L)) (G : Glow.Field d L)
    (V : Finset (Sites d L) → Glow.Field d L → ℝ) (x : Sites d L) :=
  ∑ A ∈ univ.erase ∅, price b C x A * bare k (V A) (wipe A G) 1 0

theorem swap {α β : Type} [Fintype β] (f : α → β → ℝ≥0∞) :
    (∑' a, ∑ b, f a b) = ∑ b, ∑' a, f a b := by
  have e : (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := tsum_comm
  simpa only [tsum_fintype] using e

omit [NeZero L] in
theorem never_empty (b : ℕ) (q : Loop.Tile d L ℤ) (C : Finset (Sites d L)) (x : Sites d L) :
    ¬ earns b C q x ∅ := by
  intro t
  unfold earns Bill at t
  split at t
  · have v : Scan b (load q) (neutral q) (sites C q) (front b C q) (back b C q) := chosen ..
    exact not_nonempty_empty (v.output t.1).2.1
  next i => exact i t.symm

theorem Scene.fine (r : Scene b k C G U V) (x : Sites d L) :
    (∑' s, Flip.fine b k C G U V x s) ≤ reward b k C G V x := by
  rw [show Flip.fine b k C G U V x = fun s => ∑ A, debitAt b k C G U V x A s by rfl,swap]
  rw [← sum_erase_add _ _ (mem_univ (∅ : Finset (Sites d L)))]
  have v (s : Sample d L) : debitAt b k C G U V x ∅ s = 0 := by
    simp [debitAt,never_empty]
  simp only [v,tsum_zero,add_zero]
  exact sum_le_sum fun A _ => (r.debit x A).trans (grant_bound r.par.max b k C G V x A)

end Flip
end HH
