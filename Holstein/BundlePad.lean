module

public import Holstein.BundleIdle

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {A V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m : A → ℕ} {l : Filter A}
    {k : ℕ} {t : A → Fin k → ℝ} {u : A → V → ℂ} {θ : A → V → ℝ} {U : V → ℂ} {φ : V → ℝ}
    (D : Book ρ₀) (a : V → Color) (w : P → ℂ) (F : P → V → Option Letter)


def weights (w : P → ℂ) (F : P → V → Option Letter) (p : P × (V → Bool)) :=
  w p.1 * ∏ v, fee (F p.1 v) (p.2 v)
def expandLetter (F : P → V → Option Letter) (p : P × (V → Bool)) (v : V) :=
  digit (F p.1 v) (p.2 v)

def sparse (m : ℕ) (w : P → ℂ) (F : P → V → Option Letter) : COp (Box V m) :=
  ∑ p, w p • univ.expect (fun x : Fin m => pack (fun v => event (F p v) x))

def potential (D : Book ρ₀) (a : V → Color) (θ : V → ℝ) (w : P → ℂ)
    (F : P → V → Option Letter) :=
  ∑ p, w p * ∏ v, value D (a v) (θ v) (F p v)

theorem split_potential (θ : V → ℝ) :
    potential D a θ w F = pay D a θ (weights w F) (expandLetter F) := by
  rw [pay,Fintype.sum_prod_type,potential]
  refine sum_congr rfl fun p _ => ?_
  simp only [add_value,Fintype.prod_sum,prod_mul_distrib,Finset.mul_sum,weights,expandLetter,
    mul_assoc]

theorem split_sparse (m : ℕ) :
    sparse m w F = interaction m (weights w F) (expandLetter F) := by
  rw [sparse,interaction,pulse,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only [add_event,pack_sum,pack_scale,weights,stamp,expandLetter,Finset.expect]
  rw [sum_comm]
  simp only [Finset.smul_sum,mul_smul]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  congr 1
  exact smul_comm _ _ _

theorem thermal_sparse (p : Tendsto m l atTop) (e : Tendsto u l (𝓝 U)) (o : Tendsto θ l (𝓝 φ)) :
    Tendsto (fun i => trace (probes (m i) D a (u i) (θ i) * NormedSpace.exp
      (drift V D (m i) + sparse (m i) w F))) l (𝓝 (Complex.exp (potential D a φ w F))) := by
  simp only [split_sparse,split_potential]
  exact thermal D a _ _ p e o

end Bundle
end HH
