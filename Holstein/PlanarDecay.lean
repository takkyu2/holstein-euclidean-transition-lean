module

public import Holstein.LogFees

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


open Gauge

def exponent2 (m : ℕ) (β t : ℝ) := 1 / (2 + 2048*β*t*m)
def envelope2 (u : ℝ) (r : ℕ) := exp u * ((r:ℝ)+1) ^ (-u)

theorem exponent_bounds (m : ℕ) (b : 0 ≤ β) (a : 0 ≤ t) :
    0 < exponent2 m β t ∧ exponent2 m β t ≤ 1/2 ∧
      2048*β*t*m*(exponent2 m β t)^2 ≤ exponent2 m β t := by
  unfold exponent2
  have k : 0 ≤ 2048*β*t*m := by positivity
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  field_simp
  linarith

theorem pair_site_bound (h : 3 ≤ L) (b : 0 ≤ β) (a : 0 ≤ t) (μ : ℝ)
    {U : Op (Basis (Index 2 m L) K)} (r : Frame (wire 2 m L) t U)
    (i j : Site (Index 2 m L)) :
    |hotCorrelation (wire 2 m L) t β μ U true i j| ≤
      envelope2 (exponent2 m β t) (sep j.2.1 i.2.1) := by
  let u := exponent2 m β t
  let R := sep j.2.1 i.2.1
  obtain ⟨q,l,o⟩ := exponent_bounds m b a
  have f := gauge_pairs (volt i.2.1 R u) (budget 2 m h).2.1.1
    (fun e k => volt_slow h _ R e k q.le l) a b μ r i j
  refine f.trans ?_
  have p := mul_le_mul_of_nonneg_left (volt_cost h i.2.1 R u m)
    (by positivity : 0 ≤ 16*β*t)
  let z := log ((R:ℝ)+1)
  have v : 0 ≤ z := log_nonneg (le_add_of_nonneg_left (by positivity))
  have w : volt i.2.1 R u j - volt i.2.1 R u i = u*z := by
    simp [volt,rise,z,R,sep_self]
  change 2048*β*t*m*u^2 ≤ u at o
  rw [w,envelope2,rpow_def_of_pos (by positivity),← exp_add,exp_le_exp]
  change _ ≤ u + z * -u
  change _ ≤ 16*β*t*(128*m*u^2*(1+z)) at p
  linarith only [p,mul_le_mul_of_nonneg_right o (by linarith : 0 ≤ 1+z)]

end Z8
end HH
