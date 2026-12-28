module

public import Holstein.CellCompare

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro


variable {c H x y r : ℝ} {s : Cell.Spin} {f : ℕ → ℝ}

def tiltValue (x y : ℝ) (s : Cell.Spin) (r l : ℝ) :=
  l*(x+y)/jump x y s + log (Pweight r + Pweight r + exp l * Sweight r)

def change (c k q l : ℝ) (m : ℕ) :=
  Macro.pressure (Fin m) c (tunedField (Fin m) c k q l) -
  Macro.pressure (Fin m) c k

theorem response_limit (e : Meeting c H x y s) (q : Center c H r f) (hr : 0 < r) (l : ℝ) :
    Tendsto (fun m => change c (f m) (jump x y s) l m) atTop (𝓝 (tiltValue x y s r l)) := by
  have a := center_response (g:=fun _ => 1) e q (tendsto_const_nhds (x:=l)) continuous_const
  have b : Macro.shifted (jump x y s) l (fun _ => 1) = tiltZ (jump x y s) l :=
    funext fun _ => mul_one _
  simp only [b,one_mul,mul_one] at a
  have d : 0 < Pweight r + Pweight r + exp l * Sweight r := by
    unfold Pweight Sweight
    positivity
  have h := a.log (mul_pos (exp_pos _) d).ne'
  rw [log_mul (exp_pos _).ne' d.ne',Real.log_exp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [tilted_part _ e.cpos,Real.log_div (part_pos ..).ne' (part_pos ..).ne']
  rfl

theorem low_response (x y : ℝ) (s : Cell.Spin) (hr : 0 < r) (l : ℝ) :
    2*l/jump x y s * zc x y + log (Pweight r) ≤ tiltValue x y s r l := by
  have h : 0 < Pweight r := by unfold Pweight; positivity
  have t : 0 < Sweight r := by unfold Sweight; positivity
  rw [tiltValue,show 2*l/jump x y s * zc x y = l*(x+y)/jump x y s by unfold zc;ring]
  exact add_le_add le_rfl (Real.log_le_log h (by linarith [mul_pos (exp_pos l) t]))

theorem high_response (e : Meeting c H x y s) (hr : 0 < r) (l : ℝ) :
    2*l/jump x y s * s.1 + log (Sweight r) ≤ tiltValue x y s r l := by
  have h : 0 < Pweight r := by unfold Pweight; positivity
  have t : 0 < Sweight r := by unfold Sweight; positivity
  have v : 2*l/jump x y s * s.1 = l*(x+y)/jump x y s + l := by
    have := e.jump_pos
    field_simp
    unfold jump zc
    ring
  rw [tiltValue,v,add_assoc]
  have k := Real.log_le_log (mul_pos (exp_pos l) t)
    (show exp l*Sweight r ≤ Pweight r + Pweight r + exp l*Sweight r by linarith)
  rw [Real.log_mul (exp_pos l).ne' t.ne',log_exp] at k
  exact add_le_add le_rfl k

end Z8
end HH
