module

public import Holstein.OscCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

def squareEnergy (v : Vec (Basis X K)) := mass (diagonal energy *ᵥ v)

theorem square_formula (v : Vec (Basis X K)) :
    squareEnergy v = ∑ s, v s ^ 2 * energy s ^ 2 := by
  simp only [squareEnergy,mass,mulVec_diagonal,mul_pow]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem mass_pair {Y : Type} [Fintype Y] (v u : Vec Y) :
    mass (v+u) ≤ 2*mass v + 2*mass u := by
  simp only [mass,Pi.add_apply,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i-u i)]

theorem square_atom (a : Budget w D) (s : Resolves (ham K w t μ) U) (i : Basis X K) :
    squareEnergy (U i) ≤ 2*(ev (U i) (ham K w t μ))^2 + 2*(allowance X D t μ)^2 := by
  have h : diagonal energy *ᵥ U i = ev (U i) (ham K w t μ) • U i + remainder K w t μ *ᵥ U i := by
    rw [← s.2,energy_sum,sub_mulVec,sub_add_cancel]
  have b := (control a K t μ).sq (U i)
  rw [s.1.mass_eq,mul_one] at b
  rw [squareEnergy,h]
  apply (mass_pair ..).trans
  rw [mass_scale,s.1.mass_eq,mul_one]
  exact add_le_add le_rfl (by linarith)

theorem square_weight {x C β : ℝ} (h : -C ≤ x) :
    exp (-β*x) * x^2 ≤ exp (-β*x)*C^2 + 4*exp (-(β-1)*x) := by
  rcases le_total x 0 with l|l
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by nlinarith)
      (exp_pos _).le) (by positivity)
  have k : x^2 ≤ 4*exp x := by
    rw [show x = x/2+x/2 by ring,Real.exp_add]
    have t := add_one_le_exp (x/2)
    nlinarith [exp_pos (x/2)]
  have i := mul_le_mul_of_nonneg_left k (exp_pos (-β*x)).le
  rw [mul_left_comm,← Real.exp_add,show -β*x+x = -(β-1)*x by ring] at i
  exact le_add_of_nonneg_of_le (by positivity) i

end Osc
end HH
