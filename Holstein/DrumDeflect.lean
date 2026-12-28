module

public import Holstein.DrumHellinger

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

variable {h : E → ℂ} {D : E}

def Fits (j : List E) (v w : E) : Prop :=
  w-v ∈ space j ∧ ‖w‖^2 ≤ ‖cut (space j) v‖^2 + ‖v‖^2/64

def Deflect (l j : List E) (h : E → ℂ) :=
  ∀ v ∈ space l, ∃ w, Fits j v w ∧ ∀ y, h (y+w) = h y

omit [MeasurableSpace E] [BorelSpace E]

theorem Fits.step (q : Fits j v w) (a : ‖D‖^2 ≤ k/10000) (x z : E) :
    ‖signal D (x+w+z) - signal D (x-w+z)‖^2 ≤ k*‖v‖^2/500 := by
  have n : 0 ≤ k := by linarith only [a,sq_nonneg ‖D‖]
  refine (spin_step ..).trans ?_
  simp only [inner_add_right,inner_sub_right]
  have t := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm D w) 2
  rw [sq_abs,mul_pow] at t
  have b := pow_le_pow_left₀ (norm_nonneg _) (shrink_cut (space j) v) 2
  linarith only [t,mul_le_mul_of_nonneg_right a (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_left (q.2.trans (add_le_add_left b _)) n,mul_nonneg n (sq_nonneg ‖v‖)]

theorem Fits.log_cost (q : Fits j v w) (p : Profile I k (k/16) f U) (a : space j ≤ I)
    (b : allowed j U) (t : v ∈ I) (x z : E) :
    2*(reduce j U x - U (x+z)) -
    (reduce j U (x+w) - U (x+w+z) + (reduce j U (x-w) - U (x-w+z))) ≤
      3/20*(k*‖v‖^2) := by
  have h : 0 ≤ k := by linarith only [p.strong]
  have e := (p.rigid le_rfl).after a b t 1 x
  rw [one_smul,one_pow,mul_one,chord] at e
  have i := p.hi w (x+z)
  rw [chord,add_right_comm,add_sub_right_comm x z w] at i
  have u := slides U q.1 (x+v)
  have o := slides U ((space j).neg_mem q.1) (x-v)
  rw [show x+v+(w-v) = x+w by abel] at u
  rw [show x-v + -(w-v) = x-w by abel] at o
  rw [u,o]
  have y := pow_le_pow_left₀ (norm_nonneg _) (shrink_cut (space j) v) 2
  linarith only [e,i,mul_le_mul_of_nonneg_left q.2 h,mul_le_mul_of_nonneg_left y h,
    mul_nonneg h (sq_nonneg ‖v‖)]

theorem Fits.sweep (q : Fits j v w) (p : Profile I k (k/16) f U) (a : space j ≤ I)
    (b : allowed j U) (t : v ∈ I) (s : ‖D‖^2 ≤ k/10000)
    (d : ∀ y, h (y+w) = h y) (x z : E) (r : ℝ) :
    |r| * ‖pdf j U (x+w) (x+w+z) • (signal D (x+w+z) * h (x+w+z)) -
      pdf j U (x-w) (x-w+z) • (signal D (x-w+z) * h (x-w+z))‖ ≤
    r^2/10 * (pdf j U (x+w) (x+w+z) * ‖h (x+w+z)‖^2 +
      pdf j U (x-w) (x-w+z) * ‖h (x-w+z)‖^2) +
    50/9 * (pdf j U (x+w) (x+w+z) + pdf j U (x-w) (x-w+z) -
      (2-3/20*(k*‖v‖^2)) * pdf j U x (x+z)) +
    k*‖v‖^2/20 * pdf j U (x-w) (x-w+z) := by
  have u : h (x+w+z) = h (x+z) := by rw [add_right_comm,d]
  have o : h (x-w+z) = h (x+z) := by rw [← d (x-w+z),show x-w+z+w=x+z by abel]
  rw [u,o]
  exact change_cost (exp_pos _).le (exp_pos _).le (overlap (q.log_cost p a b t x z))
    (z:=h (x+z)) _ _ (q.step s x z) r

end Drum
end HH
