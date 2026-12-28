module

public import Holstein.ChargeSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix

variable {d m L K : ℕ} [NeZero m] [NeZero L]

theorem mode_floor {t μ β : ℝ} (h : 3 ≤ L) (b : 2 ≤ β)
    (s : Osc.smallness (m+2*(d:ℝ)) t μ β ≤ 1/100)
    (z : ∀ i j : Box d L, 6/25 ≤ staggered m t β μ i j) :
    2/5 ≤ Osc.displacement (wire d m L) t β μ := by
  have hw := budget d m h
  let V := size (Box d L)
  let q := fun i j : Box d L => staggered m t β μ i j
  have y : Tendsto (fun k => ∑ i : Box d L, ∑ j, charged m t β μ i j k) atTop
      (𝓝 (∑ i, ∑ j, q i j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      staggered_limit h (by linarith : 1 ≤ β) i j
  have a : V^2*(6/25) ≤ ∑ i, ∑ j, q i j := by
    have r := sum_le_sum (s:=univ) (fun i _ =>
      sum_le_sum (s:=univ) (fun j _ => z i j))
    simp only [sum_const_univ] at r
    rw [sq,mul_assoc]
    exact r
  have p := (size_pos (Box d L)).trans_le le_rfl
  have u := Osc.motion_limit hw b t μ
  have l : 2*(∑ i, ∑ j, q i j) - V^2*(8*(1/100)) ≤ V^2*Osc.displacement (wire d m L) t β μ :=
    le_of_tendsto_of_tendsto' ((y.const_mul 2).sub_const _) (u.const_mul _) fun k => by
      rw [sampled_sum]
      have g := Heat.exists_frame k (wire d m L) t
      obtain ⟨U,f⟩ := g
      have r := Osc.heat_lower hw (f.eigen μ) b
      unfold sampleAt
      dsimp only
      rw [trace_average (ham_sym ..) (f.eigen μ)]
      have v := mul_le_mul_of_nonneg_left (show 8*Osc.smallness (m+2*(d:ℝ)) t μ β ≤
        8*(1/100) by linarith) (sq_nonneg V)
      unfold V at *
      linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg (size (Box d L))),v]
  apply le_of_mul_le_mul_left _ (show 0 < V^2 from pow_pos p _)
  linarith only [l,a]

end Z8
end HH
