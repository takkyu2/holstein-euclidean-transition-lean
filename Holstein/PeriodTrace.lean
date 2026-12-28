module

public import Holstein.PeriodIntegrate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]


theorem integrate_trace (R : Run) (s : 2*R.m < N) (u : ℝ) (A : COp (Space R V)) :
    (∑ x : V → Tri.Spin N, (massW R u x : ℂ) * trace (Sew.pad R (style u ∘ x) * A)) =
      ∑ i, (exp (u * (numberQ i / R.m)) : ℂ) * A i i := by
  simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,integrate R s u]
  simp [Matrix.one_apply, mul_ite,ite_mul]

theorem physical_exp {L : ℕ} [NeZero L] (R : Trial ρ₀) [NeZero R.m] (h : 3 ≤ L) (d : ℕ) :
    NormedSpace.exp ((-R.time) • complexify (body R (streets d L) (physical d R.m L))) =
      rel (change (arrange d R.m L)) (complexify (kernel (refH R d L) R.time)) := by
  rw [← transported R h d,← Product.spectral_heat (show (refH R d L)ᵀ = refH R d L from ham_sym ..),
    rel_exp,rel_scale]
  rfl

theorem total_graph {L : ℕ} [NeZero L] (R : Run) [NeZero R.m] (s : 2*R.m < N) (u : ℝ)
    (h : 3 ≤ L) (d : ℕ) :
    (∑ x : Tri.Config d N L, (massW R u x:ℂ) * Sew.read R (streets d L) (style u ∘ x)) =
      ((∑ i, exp (u * (total i / R.m)) * kernel (refH R d L) R.time i i : ℝ) : ℂ) := by
  simp_rw [Sew.reading R _ _ (physical d R.m L),physical_exp R h d]
  rw [integrate_trace R s u,Complex.ofReal_sum]
  refine Fintype.sum_equiv (change (arrange d R.m L)) _ _ fun i => ?_
  have q : total (change (arrange d R.m L) i) = numberQ i := by
    exact (Fintype.sum_equiv (arrange d R.m L) _ _ fun v => by rw [change_here]).symm
  rw [q,Complex.ofReal_mul]
  rfl

end Period
end HH
