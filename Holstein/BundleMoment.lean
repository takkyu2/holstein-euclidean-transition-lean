module

public import Holstein.BundleSpin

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


def letters (F : P → V → Letter) (p : Fin k → P) (v : V) (i : Fin k) := F (p i) v

def pay (D : Book ρ₀) (a : V → Color) (θ : V → ℝ) (w : P → ℂ) (F : P → V → Letter) :=
  ∑ p, w p * ∏ v, signal D (a v) (θ v) (F p v)

theorem moment (m : ℕ) (t : Fin k → ℝ) :
    Mesh.moment (drift V D m) (interaction m w F) (probes m D a u θ) (List.ofFn t) =
      ∑ p : Fin k → P, (∏ j, w (p j)) * joint m D a u θ t (letters F p) := by
  rw [interaction,expand]
  refine sum_congr rfl fun p _ => congrArg (_ * ·) (expect_congr rfl fun x _ => ?_)
  rw [flow_step,visits_label,probes,pack_mul,pack_mul,packed_trace]
  exact prod_congr rfl fun v _ => read_value D (a v) (u v) (θ v) t (letters F p v) x

omit [DecidableEq V] in
theorem powers (k : ℕ) :
    pay D a θ w F ^ k = ∑ p : Fin k → P, (∏ j, w (p j)) *
      ∏ v, ∏ j, signal D (a v) (θ v) (letters F p v j) := by
  rw [show pay D a θ w F ^ k = ∏ _ : Fin k, pay D a θ w F by simp]
  unfold pay
  rw [Fintype.prod_sum (κ:=fun _ : Fin k => P)
    (fun _ p => w p * ∏ v, signal D (a v) (θ v) (F p v))]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib,Finset.prod_comm (s:=univ) (t:=univ) (f:=fun j v =>
    signal D (a v) (θ v) (F (p j) v))]
  rfl

end Bundle
end HH
