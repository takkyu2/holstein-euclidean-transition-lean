module

public import Holstein.CubicalLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}

theorem intervals (p : Meeting c H x y s) : (wc x y)^2 ≤ 1 ∧ s.2^2 ≤ 1 := by
  have j := (p.colors (Cell.pole x) (Cell.pole y)).mpr (.inl rfl)
  have k := (p.colors s s).mpr (.inr (.inr rfl))
  have u : x^2 + (0:ℝ)^2 ≤ 1 := j.1.2
  have v : y^2 + (0:ℝ)^2 ≤ 1 := j.2.1.2
  exact ⟨by unfold wc; nlinarith [sq_nonneg (x+y)],by nlinarith [k.1.2]⟩

theorem cost_limit (p : Meeting c H x y s) (A : ℝ) (a b : Color) :
    penalty c x y s A a b ≤ 32*c := by
  obtain ⟨w,r⟩ := intervals p
  have u := p.cpos
  have m : Δ ∈ Set.Icc (7:ℝ) 8 := Cell.delta_mem
  have t : Δ * wc x y ^ 2 ≤ 8 := by nlinarith [m.1,m.2]
  have ij : 2*c*s.2^2*(1-cos A) ≤ 32*c := by
    have f : 2*s.2^2*(1-cos A) ≤ 32 := by
      nlinarith [cos_le_one A,neg_one_le_cos A,
        mul_nonneg (sq_nonneg s.2) (show 0 ≤ 1+cos A by linarith [neg_one_le_cos A])]
    linarith only [mul_le_mul_of_nonneg_left f u.le]
  have cs : c*(Δ*(wc x y ^ 2-(s.1-zc x y)^2)+s.2^2) ≤ 32*c := by
    rw [mul_comm 32]
    apply mul_le_mul_of_nonneg_left _ u.le
    nlinarith [mul_nonneg (show 0 ≤ Δ by linarith [m.1]) (sq_nonneg (s.1-zc x y))]
  have pm := mul_le_mul_of_nonneg_left t u.le
  cases a <;> cases b <;>
    simp [penalty,selfEnergy,leading,Cell.edgeC,Cell.edgeS,Cell.edgeCS,stiffness] <;>
      linarith only [cs,pm,ij,u]

theorem cost_nn (p : Meeting c H x y s) (A : ℝ) (a b : Color) :
    0 ≤ penalty c x y s A a b := by
  obtain ⟨f,h⟩ := local_costs p
  have g : 0 ≤ stiffness c s := by linarith [p.cpos]
  apply le_trans _ (h A a b)
  split_ifs <;> first | exact mul_nonneg g (sub_nonneg.mpr (cos_le_one _)) | linarith

end Tri
end HH
