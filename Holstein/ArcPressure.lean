module

public import Holstein.ArcPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d b n L : ℕ} [NeZero L] [NeZero b] [NeZero n]
variable {E : Correction d (b*n) L} {u v r : ℝ}
variable (p : Meeting c H x y s)


theorem trial_price (a : Small c E) (h : v ∈ zone (32*c)) (m : d ≤ 3)
    (f : Tight b r) (r₀ : 0 ≤ r) :
    log (n:ℝ) + (v - 1 - 3*stiffness c s*r) ≤ (ensemble p E v).pressure := by
  let V := Z8.Box d L
  let G := v - 1 - 3*stiffness c s*r
  have t : ∑ _ : V → Fin n, exp (size V*G) ≤
      normZ ((ensemble p E v).energy univ) (fun _ => True) := by
    let j := fun z : V → Fin n => arc b n ∘ z
    have q : Function.Injective j :=
      fun _ _ e => funext fun i => arc_inj b n (congrFun e i)
    refine sum_le_sum_of_injOn j q.injOn (subset_univ _) ?_ (fun _ _ _ => share_nn ..)
    intro z _
    rw [share,ite_eq_left trivial,exp_le_exp]
    exact arc_energy p a h m f r₀ z
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at t
  have q := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos n)
  have w := log_le_log (mul_pos (pow_pos q (Fintype.card V)) (exp_pos _)) t
  rw [log_mul (pow_ne_zero _ q.ne') (exp_pos _).ne',log_pow,log_exp] at w
  rw [Wall.Model.pressure,le_div_iff₀ (size_pos _),mul_comm, mul_add]
  exact w

theorem arc_ratio (n b : ℕ) [NeZero n] [NeZero b] :
    log (size (Spin (b*n))) = log (6*(b:ℝ)) + log n := by
  have q : size (Spin (b*n)) = 6*(b:ℝ)*n := by
    have j : Fintype.card Color = 3 := by decide
    simp [size,Spin,Dial,j];ring
  have u : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  rw [q,log_mul (by positivity) (Nat.cast_ne_zero.mpr (NeZero.ne n))]

end Tri
end HH
