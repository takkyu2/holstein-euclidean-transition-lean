module

public import Holstein.HarmonicExact

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {ρ₀ : Option Bool} {N : ℕ} [NeZero N]
variable {V : Type} [Fintype V] [DecidableEq V]

theorem integrate_tray (R : Trial ρ₀) [NeZero R.m] (s : 2*(R.m+1) < N)
    (u : ℝ) (A : COp (Space R V)) :
    (∑ x : V → Tri.Spin N, (tray R u x : ℂ) * trace (Sew.pad R (style u ∘ x) * A)) =
      ∑ i, (exp (u * (numberQ i / R.m)) : ℂ) * A i i := by
  have h := character_trace R s u (n:=fun _ : V => 0) (fun _ => by simp [modes]) A
  have j : packed R (fun _ : V => 0) = 1 := by
    ext i j
    simp only [packed,coeff_zero,pack_one,rel_at,Matrix.one_apply,(split R V).injective.eq_iff]
  simp only [j,waveField,character,wave,neg_zero,Int.cast_zero,zero_mul,Complex.exp_zero,
    prod_const_one,one_mul,Matrix.one_apply,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero,mul_ite,mul_one,mul_zero,ite_mul,sum_ite_eq,mem_univ,↓reduceIte] at h
  exact h

theorem weigh (R : Trial ρ₀) [NeZero R.m] (s : 2*(R.m+1) < N) (ht : 0 < R.t)
    {L : ℕ} [NeZero L] (h : 3 ≤ L) (d : ℕ) (u : ℝ) :
    (Z R d L u : ℂ) =
      ∑ x : Tri.Config d N L, (tray R (u / slope R.D) x:ℂ) * fullWeight R u x := by
  simp only [fullWeight,styleU,← Complex.ofReal_div,Sew.reading R _ _ (physical d R.m L),
    physical_exp R h d]
  rw [integrate_tray R s (u/slope R.D),Z,offset,change_mu,Complex.ofReal_sum]
  symm
  refine Fintype.sum_equiv (change (arrange d R.m L)) _ _ fun i => ?_
  have q : total (change (arrange d R.m L) i) = numberQ i :=
    (Fintype.sum_equiv (arrange d R.m L) _ _ fun v => by rw [change_here]).symm
  rw [q,Complex.ofReal_mul,chart R ht]
  rfl

end Period
end HH
