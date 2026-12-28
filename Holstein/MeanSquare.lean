module

public import Holstein.OrderedColor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}

def mse {I : Type} [Fintype I] (f : I → ℂ) (u : ℂ) := univ.expect fun x => ‖f x - u‖^2

theorem mse_nn {I : Type} [Fintype I] (g : I → ℂ) (u : ℂ) : 0 ≤ mse g u := by
  rw [mse,Fintype.expect_eq_sum_div_card]
  positivity

theorem mse_cap {I : Type} [Fintype I] [Nonempty I] (g : I → ℂ) (u : ℂ)
    {A B : ℝ} (e : ∀ i, ‖g i‖ ≤ A) (q : ‖u‖ ≤ B) : mse g u ≤ (A+B)^2 := by
  have i : ∀ x : I, ‖g x-u‖^2 ≤ (A+B)^2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (e x) q)) _
  exact (expect_le_expect (s:=univ) (fun x _ => i x)).trans_eq (expect_const univ_nonempty _)

theorem mse_move {I : Type} [Fintype I] [Nonempty I] (g : I → ℂ) (u v : ℂ) :
    mse g v ≤ 2*(mse g u + ‖u-v‖^2) := by
  have i (x : I) : ‖g x-v‖^2 ≤ 2*(‖g x-u‖^2+‖u-v‖^2) := by
    have d : ‖g x-v‖ ≤ ‖g x-u‖ + ‖u-v‖ := norm_sub_le_norm_sub_add_norm_sub (g x) u v
    exact (pow_le_pow_left₀ (norm_nonneg _) d 2).trans (by
      nlinarith [sq_nonneg (‖g x-u‖-‖u-v‖)])
  refine (expect_le_expect (s:=univ) (fun x _ => i x)).trans_eq ?_
  rw [← mul_expect,expect_add_distrib,expect_const univ_nonempty,mse]

theorem concentrate {g : ∀ m, (Fin k → Fin m) → ℂ} {v : ℂ} {C : ℝ}
    (a : ∀ m, Mark.Symmetric (g m)) (b : ∀ m, [NeZero m] → ∀ x, ‖g m x‖ ≤ C)
    (t : Tendsto (fun m => univ.expect (g m)) atTop (𝓝 v)) :
    Tendsto (fun m => mse (g m) v) atTop (𝓝 0) := by
  have u := ((Mark.collision_limit k C).add ((t.sub_const v).norm.pow 2)).const_mul 2
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall (fun _ => mse_nn _ _)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  have d := Mark.mean_square (a m) (b m)
  rw [Fintype.card_fin] at d
  exact (mse_move (g m) (univ.expect (g m)) v).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left d _) (by norm_num))

theorem mse_tendsto {I α : Type} [Fintype I] {p : Filter α} {g : α → I → ℂ} {f : I → ℂ}
    (v : ℂ) (t : ∀ i, Tendsto (fun a => g a i) p (𝓝 (f i))) :
    Tendsto (fun a => mse (g a) v) p (𝓝 (mse f v)) := by
  simp only [mse,Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun i _ => ((t i).sub_const v).norm.pow 2)).div_const _

end T5
end HH
