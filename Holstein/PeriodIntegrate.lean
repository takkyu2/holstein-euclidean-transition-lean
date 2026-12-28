module

public import Holstein.PeriodWeight

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]


def massW (R : Trial ρ₀) (u : ℝ) (x : V → Tri.Spin N) := ∏ v, unitW R N u (x v).1

def numberQ {W : Type} [Fintype W] (i : State W K) := ∑ x, charge (i x)

def split (R : Trial ρ₀) (V : Type) := (joinSites V R.m R.K).symm

omit [DecidableEq V] in
theorem number_eq (R : Trial ρ₀) (i : Space R V) :
    ∑ v, total (split R V i v) = numberQ i := by
  rw [numberQ,Fintype.sum_prod_type];rfl

theorem integrate (R : Run) (s : 2*R.m < N) (u : ℝ) (i j : Space R V) :
    (∑ x : V → Tri.Spin N, (massW R u x : ℂ) * pad R (style u ∘ x) i j) =
      (exp (u * (numberQ i / R.m)) : ℂ) * (1 : COp (Space R V)) i j := by
  let p (v : V) (a : Tri.Spin N) := (unitW R N u a.1:ℂ) *
    entry R u a (split R V i v) (split R V j v)
  have h (x : V → Tri.Spin N) :
      (massW R u x : ℂ) * pad R (style u ∘ x) i j = ∏ v, p v (x v) := by
    simp only [massW,Complex.ofReal_prod,p,prod_mul_distrib]
    rfl
  simp_rw [h]
  rw [← Fintype.prod_sum p]
  have q : (∏ v, (1 : COp (Basis (Fin R.m) R.K)) (split R V i v) (split R V j v)) =
      (1 : COp (Space R V)) i j := by
    rw [← pack_apply (fun _ : V => (1 : COp (Basis (Fin R.m) R.K))),pack_one,
      Matrix.one_apply,Matrix.one_apply]
    simp only [(split R V).injective.eq_iff]
  simp only [p,one_cell R s u,prod_mul_distrib,q,← Complex.ofReal_prod,← Real.exp_sum,
    ← Finset.mul_sum,← Finset.sum_div,number_eq]

end Period
end HH
