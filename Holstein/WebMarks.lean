module

public import Holstein.WebUnion
public import Holstein.WebGlue

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype X]
    {R : I → Finset V} {G : Gas.Net V} {f : V → ℝ} {cost price : I → ℝ}
    {live : X → Finset I} {p : Dist X} {q : X → Dist (Finset V)}

def dust := exp (-50000)
def seed (a : V) := ({a} : Finset V)
def fine (V : Type) := fun _ : V => 3*dust
def tariff (V : Type) := fun _ : V => (100:ℝ)

theorem dust_pos : 0 < dust := exp_pos _
theorem dust_le : dust ≤ 1/2 := by
  rw [dust,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (50000:ℝ)])

theorem seed_margin (V : Type) [Fintype V] : Margin (seed (V:=V)) (fine V) (tariff V) := by
  intro i
  have h : touch seed i = {i} := by ext; simp [on_touch,seed,eq_comm]
  rw [h,sum_singleton,fine,tariff,dust,mul_assoc,← exp_add,
    show (-50000:ℝ)+100 = -49900 by norm_num,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (49900:ℝ)]

omit [Fintype V] [DecidableEq V] in
theorem seed_pays (f : V → ℝ) : Pays seed f (tariff V) := by
  intro a i q j r
  rw [mem_singleton.mp q,mem_singleton.mp r,sub_self,add_zero,seed,card_singleton,
    Nat.cast_one,mul_one,tariff]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (7:ℝ) ≤ exp 7 by linarith [add_one_le_exp (7:ℝ)]) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  norm_num

end Wall.Web
end HH
