module

public import Holstein.CrestCompact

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
variable {a a' z₀ z₁ : Glow.Field d L → ℝ≥0∞} {w w' : Sites d L → ℝ≥0∞}
    {α : Type} {s : Finset α} {c : ℝ≥0∞}
    {f g : α → Glow.Field d L → ℝ≥0∞} {r₁ : α → Sites d L → ℝ≥0∞}
variable {N : α → Finset (Sites d L)} {μ : α → ℝ≥0∞}

def Rare (b : ℕ) (s : Finset α) (N : α → Finset (Sites d L)) (μ : α → ℝ≥0∞) :=
  ∀ C, (∑ i ∈ s with C ⊆ N i, μ i) ≤
    Rail.pos (-5000*Trunk.rate b*C.card) * ∑ i ∈ s, μ i

def key (b : ℕ) (C : Finset (Sites d L)) := Rail.pos (4300*Trunk.rate b*C.card)

section
omit [NeZero L]

theorem key_one (b : ℕ) (C : Finset (Sites d L)) :
    key b C * Rail.pos (-5000*Trunk.rate b*C.card) ≤ 1 := by
  rw [key,← pos_add,← Rail.pos_zero]
  have t : 0 ≤ Trunk.rate b := by linarith only [rate_min b]
  exact Rail.pos_mono (by linarith only [mul_nonneg t (Nat.cast_nonneg (α:=ℝ) C.card)])

theorem Rare.lock (a : Rare b s N μ) (C : Finset (Sites d L)) :
    ∑ i ∈ s, key b (C ∩ N i) * μ i ≤ (2:ℝ≥0∞)^C.card * ∑ i ∈ s, μ i := by
  let f := fun i B => if B ⊆ N i then key b B * μ i else 0
  have h (i) : key b (C ∩ N i) * μ i ≤ ∑ B ∈ C.powerset, f i B := by
    have p := single_le_sum (f:=f i) (fun _ _ => bot_le)
      (mem_powerset.mpr (inter_subset_left (s₁:=C) (s₂:=N i)))
    simpa [f,inter_subset_right] using p
  refine (sum_le_sum (s:=s) fun i _ => h i).trans ?_
  rw [sum_comm]
  have g (B) : ∑ i ∈ s, f i B ≤ ∑ i ∈ s, μ i := by
    unfold f
    rw [← sum_filter,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (a B) bot_le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (key_one b B) bot_le).trans_eq (one_mul _)
  refine (sum_le_sum fun B _ => g B).trans_eq ?_
  simp [nsmul_eq_mul]

end

end Crest
end HH
