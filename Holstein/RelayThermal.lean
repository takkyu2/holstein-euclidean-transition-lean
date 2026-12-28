module

public import Holstein.RelayPay
public import Holstein.RelayGenerator

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)


omit [Fintype V] [DecidableEq V] in
theorem identify (e : Arc V) :
    ∑ z : Letter, (↑(D.c * factor e z) : ℂ) *
      (signal D (a e.src) (θ e.src) z * signal D (a e.dst) (θ e.dst) (partner e z)) =
    (edgePay D a θ e : ℂ) := by
  rw [edgePay,Complex.ofReal_mul,← two_orientations]
  simp only [Fintype.sum_prod_type,pairedWeight,groupWeight,Finset.mul_sum,integrate_micro,
    orientation,factor]
  refine sum_congr rfl fun g _ => sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
  split <;> push_cast <;> ring

theorem classical_limit (g : E → Arc V) :
    potential D a θ (rates D g) (assign g) = ((∑ j, edgePay D a θ (g j) : ℝ):ℂ) := by
  rw [potential,Fintype.sum_prod_type,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [assign,signal_edge,rates,identify]

def spinTrace (m : ℕ) (D : Book ρ₀) (g : E → Arc V) (a : V → Color) (u : V → ℂ) (θ : V → ℝ) :=
  trace (probes m D a u θ * NormedSpace.exp
    ((-spinBeta (Fin m) D.c) • complexify (reduced m D g)))

variable {A : Type} {l : Filter A} {n : A → ℕ} {u : A → V → ℂ} {b : A → V → ℝ} {U : V → ℂ}

theorem spin_limit (g : E → Arc V) (p : Tendsto n l atTop)
    (e : Tendsto u l (𝓝 U)) (o : Tendsto b l (𝓝 θ)) :
    Tendsto (fun i => spinTrace (n i) D g a (u i) (b i)) l
      (𝓝 ((exp (∑ j, edgePay D a θ (g j)) : ℝ):ℂ)) := by
  rw [Complex.ofReal_exp,← classical_limit]
  refine (thermal_sparse D a (rates D g) (assign g) p e o).congr' ?_
  filter_upwards [p.eventually (eventually_gt_atTop 0)] with i z
  let : NeZero (n i) := ⟨z.ne'⟩
  rw [spinTrace,generator]

end Relay
end HH
