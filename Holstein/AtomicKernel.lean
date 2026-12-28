module

public import Holstein.OrdinaryLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {I : Type} [Fintype I] [DecidableEq I]

theorem resolved_identity (d : I → ℝ) : Resolves (diagonal d) 1 := by
  have h : Ortho (1:Op I) := by
    intro i j
    change ((1:Op I)* (1:Op I)ᵀ) i j = _
    rw [transpose_one,Matrix.one_mul,Matrix.one_apply]
  apply resolves_of_eigs h d
  intro i
  funext j
  by_cases l : i=j <;> simp [mulVec_diagonal,Matrix.one_apply,l]

theorem diagonal_kernel (d : I → ℝ) (u : ℝ) :
    kernel (diagonal d) u = diagonal (fun i => exp (-u * d i)) := by
  have h (i) : ev ((1:Op I) i) (diagonal d) = d i := by
    rw [ev_diag]
    rw [sum_eq_single i]
    · simp
    · intro j _ h
      simp [h.symm]
    · simp
  rw [kernel_by (diagonal_transpose d) (resolved_identity d),transpose_one,
    Matrix.one_mul,Matrix.mul_one]
  exact congrArg diagonal (funext fun i => by rw [weight,h])

def ampTerm (s r : Bool) (t : ℝ) (n : ℕ) : ℝ :=
  shift s 0 n * shift r 0 n * exp (-t * ((n:ℝ)+1/2))

def exactAmp (s r : Bool) (t : ℝ) :=
  exp (-t/2-1+(if s = r then 1 else -1)*exp (-t))

def sumAmp (k : ℕ) (s r : Bool) (t : ℝ) := ∑ n : Ph k, ampTerm s r t n

theorem amp_series (s r : Bool) (t : ℝ) :
    HasSum (ampTerm s r t) (exactAmp s r t) := by
  let a : ℝ := if s = r then 1 else -1
  have m : HasSum (fun n : ℕ => (a*exp (-t))^n / (n.factorial : ℝ)) (exp (a*exp (-t))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have q := m.mul_left (exp (-t/2-1))
  rw [← Real.exp_add] at q
  apply q.congr_fun
  intro n
  rw [ampTerm,shift_pair,mul_pow,← Real.exp_nat_mul,
    show -t * ((n:ℝ)+1/2) = (n:ℝ)*(-t)+(-t/2) by ring,Real.exp_add,
    sub_eq_add_neg (-t/2),Real.exp_add]
  unfold a
  ring

theorem amp_limit (s r : Bool) (t : ℝ) :
    Tendsto (fun k => sumAmp k s r t) atTop (𝓝 (exactAmp s r t)) := by
  have h := (amp_series s r t).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [sumAmp,Ph,Function.comp_def,Fin.sum_univ_eq_sum_range] using h

end EndTrace
end HH
