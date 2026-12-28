module

public import Holstein.MeshSeries

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Mesh

open Word Matrix

variable {A : Type} {l : Filter A} {I : A → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {h a f : ∀ i, COp (I i)} {C B : ℝ} {z w : ℂ}


variable [∀ i, Nonempty (I i)]

/-- Ordered moments through every fixed degree, with uniformity required
only away from the initial time, determine the perturbed trace. -/
theorem trace_limit (p : limits l h a f z w)
    (u : ∀ᶠ i in l, control (h i) (a i) (f i) z w 0 C B)
    (c : 0 ≤ C) (b : 1 ≤ B) :
    Tendsto (fun i => trace (f i * NormedSpace.exp (h i+a i))) l (𝓝 (z*Complex.exp w)) := by
  refine Metric.tendsto_nhds.mpr fun ε v => ?_
  have k : Tendsto (fun t => (t + C*(2*B)*t) * exp (2*B)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have e : Continuous (fun t => (t + C*(2*B)*t) * exp (2*B)) := by fun_prop
    simpa only [mul_zero,zero_add,zero_mul] using (e.continuousWithinAt
      (s:=Set.Ioi 0) (x:=0)).tendsto
  have y : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,j,d,g⟩ := (eventually_mem_nhdsWithin.and (y.and (k.eventually_lt_const v))).exists
  filter_upwards [small p u b j j,u] with i a' h'
  rw [dist_eq_norm]
  exact (compare a' (longer h' c b) (le_of_lt j) d c (by linarith)).trans_lt g

end Mesh
end HH
