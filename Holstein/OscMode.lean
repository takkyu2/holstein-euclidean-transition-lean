module

public import Holstein.OscSite

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

def mode (X : Type) [Fintype X] [DecidableEq X] (b : Bool) (K : ℕ) :=
  (vol X)⁻¹ • ∑ x : Site X, sign x.1 • loc x (side b K)

theorem mode_T (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    (mode X false K)ᵀ = mode X true K := by
  simp [mode,transpose_sum,loc_T,side]

theorem sum_mass {I J : Type} [Fintype I] [Fintype J] (v : I → Vec J) :
    mass (∑ i, v i) ≤ size I * ∑ i, mass (v i) := by
  simp only [mass,Finset.sum_apply]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa [size] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => v i j)

theorem all_mass (b : Bool) (v : Vec (Basis X K)) :
    (∑ x : Site X, mass ((sign x.1 • loc x (side b K)) *ᵥ v)) ≤
      cost v + vol X * (if b then 1 else 0) * mass v := by
  have w (x : Site X) : mass ((sign x.1 • loc x (side b K)) *ᵥ v) ≤
      ∑ s, v s ^ 2 * (atom (s x) + (if b then 1 else 0)) := by
    rw [smul_mulVec,mass_scale,show (sign x.1)^2 = 1 by unfold sign;split <;> norm_num,one_mul]
    exact site_mass b x v
  refine (sum_le_sum (s:=univ) fun x _ => w x).trans_eq ?_
  rw [sum_comm,cost_formula,mass,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum,sum_add_distrib,sum_const_univ,size_sites]
  unfold vol
  ring

variable [Nonempty X]

theorem mode_mass (b : Bool) (v : Vec (Basis X K)) :
    vol X * mass (mode X b K *ᵥ v) ≤
      cost v + vol X * (if b then 1 else 0) * mass v := by
  have p := vol_pos X
  rw [mode,smul_mulVec,sum_mulVec,mass_scale]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_mass _) (sq_nonneg _))
    p.le).trans ?_
  rw [size_sites,← vol,← mul_assoc,← mul_assoc,show vol X * (vol X)⁻¹^2 * vol X = 1 by
    field_simp,one_mul]
  exact all_mass b v

end Osc
end HH
