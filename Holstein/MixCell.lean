module

public import Holstein.Slack

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {U : Op I}

omit [DecidableEq I] in
theorem mix_even (U : Op I) (a : Vec I) : (mix U a)ᵀ = mix U a := by
  ext i j
  simp only [mix,of_apply,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem mix_exact (u : Ortho U) (a : Vec I) (i) : ev (U i) (mix U a) = a i := by
  rw [mix_ev]
  rw [sum_eq_single i]
  · rw [u i i,ite_eq_left rfl,one_pow,mul_one]
  · intro j _ h; rw [u j i,ite_eq_right h];simp
  · simp

theorem mix_resolves (u : Ortho U) (a : Vec I) : Resolves (mix U a) U := by
  apply resolves_of_eigs u a
  intro i
  rw [mix_eq,← mulVec_mulVec,← mulVec_mulVec]
  funext j
  change (∑ k, U k j * (diagonal a *ᵥ (U *ᵥ U i)) k) = a i * U i j
  have h (k) : (U *ᵥ U i) k = if k = i then 1 else 0 := u k i
  simp [mulVec_diagonal,h,mul_comm]

theorem mix_log (u : Ortho U) (a : Vec I) :
    logZ (mix U a) 1 = log (∑ i, exp (-a i)) := by
  rw [value (mix_even _ _) (mix_resolves u a)]
  simp only [Z,weight,mix_exact u,neg_one_mul]

theorem pull_log (e : I ≃ K) {A : Op K} (ha : Aᵀ = A) (β : ℝ) :
    logZ (pull e A) β = logZ A β := by
  have t : (pull e A)ᵀ = pull e A := by rw [← pull_T,ha]
  have g (i j) : pull e A (e.symm i) (e.symm j) = A i j := by simp
  unfold logZ
  exact congrArg log (le_antisymm
    (mono_Z ha (complete ha) (complete t).1 e e.injective (fun _ _ => rfl) β)
    (mono_Z t (complete t) (complete ha).1 e.symm e.symm.injective g β))

variable {X : Type} [Fintype X] [DecidableEq X]


theorem pulled_T (X : Type) [Fintype X] [DecidableEq X] (h : ℝ) :
    (pulled X h)ᵀ = pulled X h := by
  rw [pulled,EndTrace.completeCell,← pull_T,spin_sym]

theorem cost_log (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    logZ (mix (basis X) cost) 1 ≤ 4 * log (size X + 1) := by
  let S := ∑ i : GroupState X, exp (-chargeCost i)
  have s : 0 < S := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have f : ∑ i : Double X, exp (-cost i) = S * S := by
    rw [Fintype.sum_prod_type]
    simp only [cost,neg_add,exp_add,S,← Finset.mul_sum,← Finset.sum_mul]
  rw [mix_log (basis_ortho X),f,log_mul s.ne' s.ne']
  have t := log_le_log s (spin_count X)
  rw [log_pow] at t
  norm_num at t
  linarith

end Macro
end HH
