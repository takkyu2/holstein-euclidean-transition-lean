module

public import Holstein.BalancePoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical


variable {N : Model V S} {v ε : ℝ}

theorem attain [Nonempty S] : ∃ p, M.payoff univ p = size V * M.pressure := by
  have h : ∃ _ : V → S, True := ⟨Classical.arbitrary _,trivial⟩
  refine ⟨boltz (M.energy univ) _ h,?_⟩
  rw [pressure,mul_div_cancel₀ _ (size_pos _).ne',payoff,info]
  simp only [cyl_full,boltz_exact _ h]

theorem Across.whole_step [Nonempty S] (u : M.Across N v ε) :
    M.pressure - N.pressure ≤ max v 0 + ε * |v| := by
  obtain ⟨p,h⟩ := M.attain
  apply le_of_mul_le_mul_left _ (size_pos V)
  rw [mul_sub,← h]
  refine (sub_le_sub_left (N.full_trial p) _).trans ?_
  rw [payoff,payoff,add_sub_add_left_eq_sub,← p.sub]
  refine p.bound fun x _ => ?_
  simp only [energy,full_inner,links,expense,u.dirs,u.cost,sub_sub_sub_cancel_right,bodies,
    ← sum_sub_distrib]
  have b (i) : M.site (shiftSite i x) - N.site (shiftSite i x) ≤ max v 0 + ε * |v| := by
    have g : v * signal (M.col (shiftSite i x 0)) ≤ max v 0 := by
      unfold signal
      split <;> simp
    linarith only [g,(abs_le.mp (u.vary (shiftSite i x))).2]
  refine (sum_le_sum fun i _ => b i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul];rfl

theorem Across.step_bounds [Nonempty S] (u : M.Across N v ε) :
    min v 0 - ε * |v| ≤ M.pressure - N.pressure ∧
    M.pressure - N.pressure ≤ max v 0 + ε * |v| := by
  refine ⟨?_,u.whole_step M⟩
  have s := (u.swap M).whole_step N
  rw [abs_neg] at s
  rcases le_total v 0 with l|l
  · rw [min_eq_left l]
    rw [max_eq_left (neg_nonneg.mpr l)] at s
    linarith only [s]
  · rw [min_eq_right l]
    rw [max_eq_right (neg_nonpos.mpr l)] at s
    linarith only [s]

end Model

end Wall
end HH
