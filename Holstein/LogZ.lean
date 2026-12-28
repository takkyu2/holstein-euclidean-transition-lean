module

public import Holstein.Rotate02

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B U V : Op I} {β γ : ℝ}

def frame (A : Op I) : Op I := Euclidean.frame A

theorem complete (ha : Aᵀ = A) : Resolves A (frame A) := by
  rw [frame,Euclidean.frame,dite_eq_left (resolves_sym ha)]
  exact (resolves_sym ha).choose_spec

def logZ (A : Op I) (β : ℝ) := log (Z A (frame A) β)

theorem Z_eq (ha : Aᵀ = A) (u : Resolves A U) (v : Resolves A V) (β : ℝ) :
    Z A U β = Z A V β := by
  exact le_antisymm (mono_Z ha v u.1 id Function.injective_id (fun _ _ => rfl) β)
    (mono_Z ha u v.1 id Function.injective_id (fun _ _ => rfl) β)

theorem value (ha : Aᵀ = A) (u : Resolves A U) (β : ℝ) : logZ A β = log (Z A U β) := by
  rw [logZ,Z_eq ha (complete ha) u]

theorem stationary (ha : Aᵀ = A) (u : Resolves A U) (i : I) (R : Op I) :
    ev (U i) (br A R) = 0 := by
  rw [br,ev_sub,ev_mul,ev_mul,ha,u.2,dotProduct_smul,smul_dotProduct]
  rw [dotProduct_mulVec,mulVec_transpose,sub_self]

variable [Nonempty I]

theorem variational (ha : Aᵀ = A) (hu : Resolves A U) (β γ : ℝ) (B : Op I)
    (hb : Bᵀ = B) :
    logZ A β - logZ B γ ≤
    ∑ i, Heat.prob A U β i * (γ*ev (U i) B - β*ev (U i) A) := by
  rw [value ha hu,sub_le_iff_le_add',← sub_le_iff_le_add,← exp_le_exp,Real.exp_sub,
    exp_log (Z_pos ..),logZ,exp_log (Z_pos ..),div_le_iff₀ (exp_pos _)]
  have p : ∑ i, Heat.prob A U β i * (-(γ*ev (U i) B - β*ev (U i) A)) =
      -(∑ i, Heat.prob A U β i * (γ*ev (U i) B - β*ev (U i) A)) := by
    simp only [mul_neg,sum_neg_distrib]
  have q := jensen_exp (fun i => (prob_pos A U β i).le) (prob_sum A U β) _ p
  have e : exp (-(∑ i, Heat.prob A U β i * (γ*ev (U i) B - β*ev (U i) A))) * Z A U β ≤
      Z B (frame B) γ := by
    refine (mul_le_mul_of_nonneg_right q (Z_pos ..).le).trans ?_
    rw [Finset.sum_mul]
    have c (i) : Heat.prob A U β i * exp (-(γ * ev (U i) B - β * ev (U i) A)) * Z A U β =
        weight B U γ i := by
      rw [Heat.prob,div_mul_eq_mul_div,div_mul_cancel₀ _ (Z_pos ..).ne',weight,weight,← exp_add]
      congr 1
      ring
    simp_rw [c]
    exact mono_Z hb (complete hb) hu.1 id Function.injective_id (fun _ _ => rfl) γ
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm] at e
  exact e

omit [DecidableEq I] in
theorem average_bound (A U : Op I) (β : ℝ) (f : I → ℝ) (a : ℝ)
    (p : ∀ i, f i ≤ a) : (∑ i, Heat.prob A U β i * f i) ≤ a :=
  (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (p i)
    (prob_pos A U β i).le).trans_eq (by rw [← sum_mul,prob_sum,one_mul])

theorem perturb (ha : Aᵀ = A) (hb : Bᵀ = B) (β γ R : ℝ)
    (p : ∀ v, mass v = 1 → γ * ev v B - β * ev v A ≤ R) :
    logZ A β - logZ B γ ≤ R :=
  (variational ha (complete ha) β γ B hb).trans (average_bound _ _ _ _ _
    fun i => p _ ((complete ha).1.mass_eq i))

end Flow
end HH
