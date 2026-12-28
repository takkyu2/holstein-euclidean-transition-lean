module

public import Holstein.VacInsert

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Vacancy

open Heat Flow Matrix Word Kubo
variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {x : Site X} {e : Edge X} {b : Bool}

theorem site_diff {s r : Basis X K} (h : loc x (switch true K) s r ≠ 0) :
    energy s = energy r ∧ total s - total r = -2 ∧ ∀ y, (s y).1.1 = (r y).1.1 := by
  obtain ⟨p,u,v,f⟩ := hit h
  refine ⟨sum_congr rfl fun y _ => ?_,?_,fun y => ?_⟩
  · by_cases k : y = x
    · simp [k,atom,u,v,f]
    rw [p _ k]
  · rw [total,total,← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
    · norm_num [charge,u,v,sign]
    intro y _ k
    rw [p _ k,sub_self]
  by_cases k : y = x
  · rw [k,u,v]
  rw [p _ k]

theorem remote (a : Off x e) (K : ℕ) :
    br (JW e (hop K)) (loc x (switch true K)) = 0 := by
  have g : loc x (switch true K) * diagonal (HH.string e) =
      diagonal (HH.string e) * loc x (switch true K) := by
    ext s r
    rw [diagonal_mul,mul_diagonal]
    by_cases h : loc x (switch true K) s r = 0
    · simp [h]
    simp only [HH.string,(site_diff h).2.2,mul_comm]
  rw [br,JW,← Matrix.mul_assoc (loc _ _),g,Matrix.mul_assoc,Matrix.mul_assoc,Kubo.remote a,sub_self]

theorem comm_site (x : Site X) (K : ℕ) :
    br (diagonal energy) (loc x (switch true K)) = 0 ∧
    br (diagonal total) (loc x (switch true K)) = (-2:ℝ) • loc x (switch true K) := by
  constructor <;> ext i j <;> rw [br_diag]
  · by_cases h : loc x (switch true K) i j = 0
    · simp [h]
    rw [(site_diff h).1,sub_self,zero_mul,Matrix.zero_apply]
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases h : loc x (switch true K) i j = 0
  · simp [h]
  rw [(site_diff h).2.1]

end Vacancy
end HH
