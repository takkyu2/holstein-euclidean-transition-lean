module

public import Holstein.LensHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}

open Z8
variable [NeZero N] [NeZero S.m] {b : ℝ} {P : Wall.Dist (Tri.Sample d N L)}
    {i j : Sites d L} {U : Op (Basis (Index d S.m L) S.K)}

def gain (m : ℕ) (t : ℝ) := (2*size (Fin m))^2 / t^2

theorem gain_nn (m : ℕ) (t : ℝ) : 0 ≤ gain m t :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem physical (p : Seed d N L S v) (e : i ≠ j) (h : Frame (wire d S.m L) S.t U)
    (x y : Site (Fin S.m)) :
    hotCorrelation (wire d S.m L) S.t S.time (field S.m S.t (atU S v)) U true (leg i x) (leg j y) =
      gain S.m S.t * (quantum S.D.s.2)^2 * contrast S v i j N x y := by
  rw [hot h]
  simp only [contrast,meter,read_amount S v _ p e,← sub_div,← add_div,← mul_sub,← mul_add,
    four S v e,gain]
  have a := Period.radius_pos S.D
  have b := p.hop
  have c := size_pos (Fin S.m)
  rw [Period.Z]
  field_simp

omit [NeZero N] in
theorem radius (p : Law a S v b P) : (quantum S.D.s.2)^2 ≤ 1 := by
  have h : quantum S.D.s.2 ≤ 1 := by
    unfold quantum
    have f := mul_le_mul_of_nonneg_left p.radius (exp_pos (-2)).le
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2:ℝ) ≤ 0)]
  nlinarith [Period.radius_pos S.D]

def pref (m : ℕ) (t : ℝ) := gain m t * (16 * (cap * 3))

omit [NeZero N] [NeZero S.m] in
theorem pref_nn (m : ℕ) (t : ℝ) : 0 ≤ pref m t :=
  mul_nonneg (gain_nn _ _) (by have := cap_pos;positivity)

def tight {m : ℕ} (a : Bool) (t : ℝ) (i j : Sites d L) (M : Op (Site (Index d m L))) :=
  ∀ x y s r : Site (Fin m),
    |M (leg i x) (leg j y) - (if a then M (leg i s) (leg j r) else 0)| ≤
      pref m t * exp (-(sep i j:ℝ)/4)

theorem site_control (p : Law a S v b P) (e : i ≠ j) (h : Frame (wire d S.m L) S.t U) :
    tight a S.t i j (hotCorrelation (wire d S.m L) S.t S.time (field S.m S.t (atU S v)) U true) := by
  intro x y s r
  have q : |contrast S v i j N x y - (if a then contrast S v i j N s r else 0)| ≤
      16 * (cap * fade i j) := by
    cases a
    · rw [ite_eq_right (by decide),sub_zero]
      exact (low_contrast p i j x y).trans (mul_le_mul_of_nonneg_right
        (by norm_num) (by unfold cap fade;positivity))
    exact high_contrast p e x y s r
  rw [physical p.toSeed e h,physical p.toSeed e h,← mul_ite_zero,← mul_sub,abs_mul,
    abs_of_nonneg (mul_nonneg (gain_nn ..) (sq_nonneg _))]
  refine (mul_le_mul (mul_le_of_le_one_right (gain_nn ..) (radius p)) q
    (abs_nonneg _) (gain_nn ..)).trans_eq ?_
  unfold pref fade
  ring

end Lens
end HH
