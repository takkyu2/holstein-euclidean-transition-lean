module

public import Holstein.FlipFreeze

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

omit [NeZero L] in
theorem orbit_nil (p : List (Finset (Sites d L))) (s : Sample d L) :
    orbit act p (fun _ => 0) s = 0 := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih => simp only [orbit,ih,add_zero]

theorem orbit_debit (v : Frame b C s₀.1 p Y) (m : ∀ A ∈ o, A ∈ p)
    (k : ℝ) (G : Glow.Field d L) (U : Glow.Field d L → ℝ)
    (V : Finset (Sites d L) → Glow.Field d L → ℝ) (x : Sites d L) (A : Finset (Sites d L))
    [Decidable (Bill b (load s₀.1) p Y x A)] :
    orbit act o (debitAt b k C G U V x A) s₀ =
      if Bill b (load s₀.1) p Y x A then
        if Y = ∅ then credit b s₀.1 A * orbit act o (atom k U G 1 0) s₀
        else prize b s₀.1 x A (count C A) * orbit act o (baseline k V G A) s₀
      else 0 := by
  by_cases h : Bill b (load s₀.1) p Y x A
  · rw [ite_eq_left h]
    by_cases a : Y = ∅
    · rw [ite_eq_left a,← orbit_mul]
      refine freeze m v fun t e w => ?_
      simp only [debitAt,earns,e.eq.1,e.eq.2,w,ite_eq_left h,ite_eq_left a,credit]
    rw [ite_eq_right a,← orbit_mul]
    refine freeze m v fun t e w => ?_
    simp only [debitAt,earns,e.eq.1,e.eq.2,w,ite_eq_left h,ite_eq_right a,prize_eq w]
  rw [ite_eq_right h,← orbit_nil o s₀]
  refine freeze m v fun t e w => ?_
  simp only [debitAt,earns,e.eq.1,e.eq.2,w,ite_eq_right h]

theorem Scene.debit (r : Scene b k C G U V) (x : Sites d L) (A : Finset (Sites d L)) :
    (∑' t, debitAt b k C G U V x A t) ≤ ∑' t, grant b k C G V x A t := by
  classical
  let R := fun p : List (Finset (Sites d L)) => p.filter fun B => B ≠ A
  have m : ∀ p, ∀ B ∈ R p, B ∈ p := fun _ _ i => (List.mem_filter.mp i).1
  refine each r.par C R m ?_ ?_
  · intro t h
    unfold debitAt grant
    split
    · split
      · rw [atom_zero h,mul_zero];exact bot_le
      exact le_rfl
    exact bot_le
  intro t h p Y w
  rw [orbit_debit w (m p),orbit_grant w (m p)]
  split
  next i =>
    split
    · obtain ⟨l,s,rfl⟩ := r.family w h
      simpa only [map_detach,R] using reduce_credit r s i
    exact le_rfl
  exact bot_le

end Flip
end HH
