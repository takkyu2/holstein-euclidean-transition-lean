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

def weighted (D : Glow.Field d L) (w : Sites d L → ℝ≥0∞) :=
  ∑ e : Roads d L, ENNReal.ofReal ((D e)^2) * w e.1

def lengthSq (D : Glow.Field d L) := ENNReal.ofReal (‖D‖^2)

section
omit [NeZero L]

theorem weighted_const (D : Glow.Field d L) (t : ℝ≥0∞) :
    weighted D (fun _ => t) = lengthSq D * t := by
  unfold weighted lengthSq
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem weighted_mono (D : Glow.Field d L) {v w : Sites d L → ℝ≥0∞}
    (h : ∀ x, v x ≤ w x) : weighted D v ≤ weighted D w :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) bot_le

theorem orbit_weighted (p : List (Finset (Sites d L))) (D : Glow.Field d L)
    (w : Sites d L → Sample d L → ℝ≥0∞) (s : Sample d L) :
    orbit act p (fun t => weighted D (fun x => w x t)) s =
      weighted D (fun x => orbit act p (w x) s) := by
  unfold weighted
  rw [orbit_sum]
  exact sum_congr rfl fun _ _ => orbit_mul ..

theorem sum_weighted {α : Type} (D : Glow.Field d L) (w : Sites d L → α → ℝ≥0∞) :
    (∑' s, weighted D (fun x => w x s)) = weighted D (fun x => ∑' s, w x s) := by
  unfold weighted
  rw [swap]
  exact sum_congr rfl fun _ _ => ENNReal.tsum_mul_left

theorem fuel_neg (l : List (Token d L)) (δ : ℝ) (D : Glow.Field d L) :
    fuel δ l (-D) = fuel δ l D := by
  simp only [fuel,norm_neg,taxes_edges,PiLp.neg_apply,neg_sq]

end

include r s
theorem fee_empty (e : Y=∅) (D : Glow.Field d L) :
    fuel (unit b) l D * orbit act (l.map Token.core) (atom k U G 1 0) s₀ ≤
      lengthSq D * orbit act (l.map Token.core) (atom k U G 1 0) s₀ +
        weighted D (fun x => orbit act (l.map Token.core) (fine b k C G U V x) s₀) := by
  subst Y
  have t := s.limit r.par.max (unit_pos _).le le_rfl D
  have v := ENNReal.ofReal_le_ofReal t
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ =>
    mul_nonneg (amount_nn ..) (sq_nonneg _))] at v
  rw [fuel,ENNReal.ofReal_add (sq_nonneg _) (taxes_nn ..),add_mul]
  refine add_le_add_right ((mul_le_mul_of_nonneg_right v bot_le).trans_eq ?_) _
  rw [sum_mul]
  have f : Frame b C s₀.1 (l.map Token.core) ∅ := s.scan
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [empty_fee f,ENNReal.ofReal_mul (amount_nn ..),mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _),
    mul_assoc]

end Flip
end HH
