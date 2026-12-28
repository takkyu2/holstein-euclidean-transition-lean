module

public import Holstein.TransferLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


variable {A : Type} {l : Filter A} {N : A → ℕ} {t : A → ℝ} {b C R : ℝ}

theorem thermal (r : Simple g) (h : ℝ)
    (T : ∀ K, Op (State W K)) (c : ∀ K, Columns g (T K)) (a : ∀ K, (T K)ᵀ = T K)
    (v : ∀ K, Bnd (T K) C)
    (j : Tendsto N l atTop) (d : Tendsto t l (𝓝[>] 0)) (p : 0 < b)
    {F : ∀ i, COp (State W (N i))} {G : COp (Low W)}
    (f : ∀ᶠ i in l, OpBound (F i) R)
    (u : Tendsto (fun i => (F i).submatrix (ground (N i)) (ground (N i))) l (𝓝 G)) :
    Tendsto (fun i => trace (F i * NormedSpace.exp
      ((-(b/t i^2)) • complexify (hamAt (atomic (T (N i)) h) (t i))))) l
      (𝓝 (trace (G * NormedSpace.exp ((-b) • complexify (reduction g h))))) := by
  exact Schur.thermal_limit (L:=fun i => atomic (T (N i)) h)
    (fun i => valid (c _) (a _) (v _) h) d p (fun i => cost_sum W (N i))
    ((result_matrix g r h T c a).comp j) (symm_reduction ..) f u

end Transition
end HH
