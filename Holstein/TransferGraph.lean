module

public import Holstein.TransferPair
public import Holstein.TransferString

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


def network (K : ℕ) (g : E → Link W) (r : ∀ i, Route (g i)) := ∑ i, localHop K (g i) (r i)

theorem bond_column (e : Link W) (r : Route e) (s : Low W) (f : State W K → ℝ) :
    ∑ z, localHop K e r z (ground K s) * f z =
      ∑ p : Exc K, amplitude e s p * f (hit e s p) := by
  simp only [localHop,Matrix.smul_apply,smul_eq_mul,mul_diagonal,string_ground,mul_one,
    mul_assoc,← Finset.mul_sum]
  rw [place_column]
  exact core_column e r.hand s (fun p => f (changePair e (ground K s) p))

theorem network_column (K : ℕ) (g : E → Link W) (r : ∀ i, Route (g i)) :
    Columns g (network K g r) := by
  intro s f
  simp only [network,Matrix.sum_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => bond_column (g i) (r i) s f

theorem network_symm (K : ℕ) (g : E → Link W) (r : ∀ i, Route (g i)) :
    (network K g r)ᵀ = network K g r := by
  simp only [network,transpose_sum,local_symm]

theorem network_bound (K : ℕ) (g : E → Link W) (r : ∀ i, Route (g i)) :
    Bnd (network K g r) (∑ i, |(g i).scale| * 16) :=
  Bnd.sum fun i _ => local_bound K (g i) (r i)

def ham (K : ℕ) (g : E → Link W) (r : ∀ i, Route (g i)) (h t : ℝ) :=
  hamAt (atomic (network K g r) h) t

variable {A : Type} {l : Filter A} {N : A → ℕ} {t : A → ℝ} {b R : ℝ}

theorem graph_limit (r : ∀ i, Route (g i)) (s : Simple g) (h : ℝ)
    (j : Tendsto N l atTop) (d : Tendsto t l (𝓝[>] 0)) (p : 0 < b)
    {F : ∀ i, COp (State W (N i))} {G : COp (Low W)}
    (f : ∀ᶠ i in l, OpBound (F i) R)
    (u : Tendsto (fun i => (F i).submatrix (ground (N i)) (ground (N i))) l (𝓝 G)) :
    Tendsto (fun i => trace (F i * NormedSpace.exp
      ((-(b/t i^2)) • complexify (ham (N i) g r h (t i))))) l
      (𝓝 (trace (G * NormedSpace.exp ((-b) • complexify (reduction g h))))) :=
  thermal s h (fun k => network k g r) (fun k => network_column k g r)
    (fun k => network_symm k g r) (fun k => network_bound k g r) j d p f u

end Transition
end HH
