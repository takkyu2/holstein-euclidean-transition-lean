module

public import Holstein.Variance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

def Aligned (c H : ℝ) := 0 < c ∧ ∀ a b, Cell.Minimizes Δ c H a b → a.2 = b.2

theorem classified {H : ℝ} (hc : 1000000 ≤ c) (hk : H ∈ Set.Icc 0 (Δ-1/32)) :
    Aligned c H := by
  refine ⟨by linarith,fun a b m => ?_⟩
  rcases m.branches Cell.delta_mem hc hk with ⟨u,v,_⟩|⟨rfl,rfl⟩
  · exact u.trans v.symm
  rfl

theorem crossing {H x y : ℝ} {s : Cell.Spin} (e : Meeting c H x y s) : Aligned c H := by
  refine ⟨e.cpos,fun a b m => ?_⟩
  rcases (e.colors a b).mp m with u|u|u <;> exact congrArg (fun p : Point => p.1.2) u |>.trans
    (congrArg (fun p : Point => p.2.2) u).symm

def variance (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (e : Bool) :=
  reading X c h ((diff X e)ᵀ * diff X e)
def skew (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :=
  √(variance X c h true + variance X c h false)

theorem var_nn (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (e : Bool) :
    0 ≤ variance X c h e := read_positive ..

theorem skew_bound (e : Bool) (c h : ℝ) (p : Bnd A 1) :
    |reading X c h (A * diff X e)| ≤ skew X c h := by
  rw [skew,← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _),sq_abs,
    sq_sqrt (add_nonneg (var_nn ..) (var_nn ..))]
  refine (read_square _ _ p _).trans ?_
  cases e
  · exact le_add_of_nonneg_left (var_nn ..)
  exact le_add_of_nonneg_right (var_nn ..)

theorem var_limit {H : ℝ} {f : ℕ → ℝ} (u : Aligned c H) (t : Tendsto f atTop (𝓝 H))
    (e : Bool) : Tendsto (fun n => variance (Fin n) c (f n) e) atTop (𝓝 0) := by
  have m := pin (g:=misfit) (r:=0) u.1 t (by unfold misfit; fun_prop)
    (fun a b v => by simp [misfit,u.2 a b v])
  have d := (((slack_limit u.1 t).div_const 2).add m).add (size_limit.const_div_atTop 2)
  rw [zero_div,add_zero,add_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall (fun _ => var_nn ..)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact variance_estimate _ _ _ _

theorem skew_limit {H : ℝ} {f : ℕ → ℝ} (u : Aligned c H) (t : Tendsto f atTop (𝓝 H)) :
    Tendsto (fun n => skew (Fin n) c (f n)) atTop (𝓝 0) := by
  simpa only [skew,add_zero,sqrt_zero] using
    ((var_limit u t true).add (var_limit u t false)).sqrt

end Moment
end HH
