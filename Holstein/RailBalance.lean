module

public import Holstein.RailSlope
public import Holstein.RailWeight

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk Globe
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

theorem balance {A B C : ℝ≥0∞} (i : A ≠ ⊤) (j : B ≠ ⊤) (m : C ≠ ⊤)
    {s t g : ℝ} (h : 0 ≤ g) (e : 0 ≤ s) (a : 0 ≤ t)
    (r : (g-s*t)*(A.toReal+B.toReal) ≤ 2*C.toReal) :
    ENNReal.ofReal g * (A+B) ≤ 2*C +
      ENNReal.ofReal s * (ENNReal.ofReal t*A + ENNReal.ofReal t*B) := by
  rw [← mul_add]
  have u := ENNReal.ofReal_le_ofReal (show g*(A.toReal+B.toReal) ≤
    2*C.toReal + s*(t*(A.toReal+B.toReal)) by linarith only [r])
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul h,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul e,ENNReal.ofReal_mul a,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal i,ENNReal.ofReal_toReal j,ENNReal.ofReal_toReal m] at u
  simpa only [ENNReal.ofReal_ofNat] using u

theorem Ready.ratio (r : Ready b k δ U l Y) (e : J ∈ spanOn (foot Y))
    (f : ∀ x ∉ Y, ∀ i j, Glow.curl H x i j = 0) (D : Glow.Field d L) :
    tilt k D * (stream k U 1 D l H J + stream k U 1 (-D) l H J) ≤
      2*stream k U 1 0 l H J + fuel δ l D *
        (costAt k U D l H J + costAt k U (-D) l H J) := by
  have k₀ := r.par.toCool.large
  have v := r.plan.ratio r.seed (by have := r.par.min;omega) r.par.max k₀ e f D
  have y := taxes_nn δ l D
  refine balance (r.finite e _ _) (r.finite e _ _) (r.finite e _ _)
    (add_nonneg zero_le_one (gain_nn r.par.toCool.pos.le D)) (by positivity)
    (zero_le_one.trans (factor_one k H J)) (le_trans ?_ v)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (rebate_le (by linarith only [k₀]) H J D y) _)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

end Rail
end HH
