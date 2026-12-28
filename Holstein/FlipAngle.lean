module

public import Holstein.FlipLast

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
variable (r : Scene b k C G U V)
    (s : Scheme b k s₀.1 (polar G s₀.2) (sites C s₀.1) l Y)

theorem gap (k : ℝ) (U : Glow.Field d L → ℝ) (G F : Glow.Field d L)
    (p : List (Finset (Sites d L))) (s : Sample d L) :
    orbit act p (atom k U G (Wave.defect F) 0) s ≤ 2 * orbit act p (atom k U G 1 0) s := by
  induction p generalizing s with
  | nil =>
    unfold atom massAt
    rw [orbit,orbit]
    split
    · exact all_gap _ _ _ [] _ _ _
    simp
  | cons a p ih =>
    rw [orbit,orbit,mul_add]
    exact add_le_add (ih _) (ih _)

include r s

theorem angle (e : reads x y F) (h : ‖F‖ ≤ 30) :
    orbit act (l.map Token.core) (atom k U G (Wave.defect F) 0) s₀ ≤
      blur b k * orbit act (l.map Token.core) (atom k U G 1 0) s₀ +
      2 * (orbit act (l.map Token.core) (fine b k C G U V x) s₀ +
        orbit act (l.map Token.core) (fine b k C G U V y) s₀) := by
  by_cases t : Y=∅ ∧ ∀ a ∈ l, outer a.n ≤ sep x a.z ∧ outer a.n ≤ sep y a.z
  · obtain ⟨rfl,g⟩ := t
    exact (visible r s e h g).trans le_self_add
  refine (gap ..).trans (le_trans ?_ le_add_self)
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  by_cases a : Y = ∅
  · subst Y
    simp only [true_and,eq_self] at t
    push Not at t
    obtain ⟨c,i,j⟩ := t
    by_cases v : outer c.n ≤ sep x c.z
    · exact (hidden (V:=V) (U:=U) s i (j v).le).trans le_add_self
    exact (hidden (V:=V) (U:=U) s i (le_of_not_ge v)).trans le_self_add
  exact (full_last r s (nonempty_iff_ne_empty.mpr a) x).trans le_self_add

end Flip
end HH
