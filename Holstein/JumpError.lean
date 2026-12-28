module

public import Holstein.CornerLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Heat

def limitingJump := √(Δ^2-1)/(Δ+1)
def jumpError (c : ℝ) := 4 * exp (-(c/20)) + exp (-(c/32)) + 4/c/(Δ+1)

theorem jump_error_zero : Tendsto jumpError atTop (𝓝 0) := by
  have q (x : ℝ) (h : 0 < x) :
      Tendsto (fun c : ℝ => exp (-(c/x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const h))
  have r := (((q 20 (by norm_num)).const_mul 4).add (q 32 (by norm_num))).add
    ((tendsto_id.const_div_atTop (4:ℝ)).div_const (Δ+1))
  simp only [mul_zero,add_zero,zero_div] at r
  exact r

theorem Gap.error {c H z v a b : ℝ} (g : Gap c z v a b)
    (hh : H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c)) (s : v = H/(Δ+1))
    (u : z ∈ Set.Icc 0 (exp (-(c/32)))) :
    |(b-a)-limitingJump| ≤ jumpError c := by
  have e : 0 < Δ+1 := by unfold Δ; positivity
  have l := div_lt_div_of_pos_right hh.1 e
  have r := div_lt_div_of_pos_right hh.2 e
  rw [add_div] at r
  obtain ⟨_,_,_,_,f,j,_⟩ := g
  obtain ⟨f₀,f₁⟩ := abs_le.mp f
  obtain ⟨j₀,j₁⟩ := abs_le.mp j
  rw [abs_le,limitingJump,jumpError]
  constructor <;> linarith only [l,r,s,u.1,u.2,f₀,f₁,j₀,j₁]

end Z8
end HH
