module

public import Holstein.BundleMoment

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m k : ℕ}
    (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ)
    (w : P → ℂ) (F : P → V → Letter)


def price (V : Type) [Fintype V] (w : P → ℂ) := (∑ p, ‖w p‖) * ∏ _ : V, (6:ℝ)
def toll (D : Book ρ₀) (a : V → Color) (U : V → ℂ) := ∏ v, reserve D (a v) (U v)

omit [DecidableEq V] in
theorem toll_nn (U : V → ℂ) : 0 ≤ toll D a U :=
  Finset.prod_nonneg fun _ _ => reserve_nn ..

theorem moment_cap [NeZero m] {t : Fin k → ℝ} (j : Mesh.legal (List.ofFn t)) {U : V → ℂ}
    (e : ∀ v, ‖(anchor D (a v) (u v))⁻¹‖ * 2 ≤ reserve D (a v) (U v)) :
    ‖Mesh.moment (drift V D m) (interaction m w F) (probes m D a u θ) (List.ofFn t)‖ ≤
      toll D a U * (price V w)^k := by
  rw [moment]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ p : Fin k → P, (∏ j, ‖w (p j)‖) * (toll D a U * (∏ _ : V, (6:ℝ))^k) := by
      refine sum_le_sum fun p _ => ?_
      rw [norm_mul,norm_prod]
      exact mul_le_mul_of_nonneg_left (joint_cap m D a u θ j _ e)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul,← Fintype.prod_sum (κ:=fun _ : Fin k => P) (fun _ p => ‖w p‖),
        prod_const,card_univ,Fintype.card_fin,price,mul_pow]
      ring

def ceiling (V : Type) [Fintype V] (w : P → ℂ) (z : ℂ) :=
  max 1 (max (price V w) ‖z‖)

theorem guard [NeZero m] {U : V → ℂ}
    (e : ∀ v, ‖(anchor D (a v) (u v))⁻¹‖ * 2 ≤ reserve D (a v) (U v)) (z : ℂ) :
    Mesh.control (drift V D m) (interaction m w F) (probes m D a u θ) 1 z 0
      (toll D a U+1) (ceiling V w z) := by
  intro q i _
  let t := q.get
  have h : Mesh.legal (List.ofFn t) := by simpa only [t,List.ofFn_get] using i
  have b := moment_cap D a u θ w F (m:=m) h e
  rw [show List.ofFn t = q from List.ofFn_get _] at b
  rw [one_mul,add_mul,one_mul]
  refine (norm_sub_le ..).trans (add_le_add (b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ?_ ?_ _) (toll_nn ..))) ?_)
  · unfold price;positivity
  · exact le_max_of_le_right (le_max_left ..)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_of_le_right (le_max_right ..)) _

end Bundle
end HH
