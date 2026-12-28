module

public import Holstein.KuboLine

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Vacancy

open Heat Flow Matrix Word Kubo
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H U A : Op I}
    {β B : ℝ}

omit [DecidableEq I] in
theorem tangent (H U : Op I) (β L : ℝ) (i j : I) :
    (1+L) * Heat.prob H U β i ≤ exp L * Heat.prob H U β j +
      β * (Heat.prob H U β i * energyDiff H U i j) := by
  have e : exp (L - β * energyDiff H U i j) * Heat.prob H U β i =
      exp L * Heat.prob H U β j := by
    rw [Heat.prob,Heat.prob,weight,weight,← mul_div_assoc,← mul_div_assoc,
      ← exp_add,← exp_add,energyDiff]
    congr 2
    ring
  rw [← e]
  have f := mul_le_mul_of_nonneg_right (add_one_le_exp (L - β * energyDiff H U i j))
    (prob_pos H U β i).le
  linarith only [f]

theorem panel_bound (a : Hᵀ = H) (u : Resolves H U) (A : Op I) (β L : ℝ) :
    (1+L) * Heat.average H U β (fun i => mass (A *ᵥ U i)) ≤
      exp L * Heat.average H U β (fun i => mass (Aᵀ *ᵥ U i)) +
        β * Heat.average H U β (fun i => ev (U i) (Aᵀ * br H A)) := by
  rw [mass_panel u,mass_panel u,bracket_panel a u,Kubo.flip]
  simp only [panel,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [← mul_assoc,← add_mul]
  rw [mul_assoc β]
  exact mul_le_mul_of_nonneg_right (tangent H U β L i j) (sq_nonneg _)

def deficit (L : ℝ) := 1 / (1+L+exp L)

theorem deficit_pos {L : ℝ} (h : 0 ≤ L) : 0 < deficit L := by
  unfold deficit;positivity

theorem occupation (a : Hᵀ = H) (u : Resolves H U) (b : 0 ≤ β) (q : Bnd A 1)
    (k : Bnd (br H A) B) {r : ℝ}
    (f : r ≤ Heat.average H U β (fun i => mass (A *ᵥ U i)))
    (g : Heat.average H U β (fun i => mass (Aᵀ *ᵥ U i)) ≤ 1-r) :
    r ≤ 1 - deficit (β*B) := by
  have l := mul_nonneg b k.1
  have j : Heat.average H U β (fun i => ev (U i) (Aᵀ * br H A)) ≤ B := by
    refine (av_le H U β fun i => ?_).trans_eq (av_const _ _ _ B)
    simpa [u.1.mass_eq i] using (abs_le.mp ((q.T.mul k).expect (U i))).2
  have z := (mul_le_mul_of_nonneg_left f (by linarith : 0 ≤ 1+β*B)).trans
    ((panel_bound a u A β (β*B)).trans
      (add_le_add (mul_le_mul_of_nonneg_left g (exp_pos _).le) (mul_le_mul_of_nonneg_left j b)))
  rw [deficit,le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [z]

end Vacancy
end HH
