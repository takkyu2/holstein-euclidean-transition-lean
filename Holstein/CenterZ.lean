module

public import Holstein.Meeting

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def Pweight (r : ℝ) := 1 / (r+2)
def Sweight (r : ℝ) := r / (r+2)
def Center (c H r : ℝ) (h : ℕ → ℝ) :=
  Tendsto h atTop (𝓝 H) ∧ ∀ᶠ n in atTop,
    wp (Fin n) c (h n) = Pweight r ∧ wm (Fin n) c (h n) = Pweight r ∧
    ws (Fin n) c (h n) = Sweight r

variable {c H x y r : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}

theorem select_center (e : Meeting c H x y s) (hr : 0 < r) :
    ∃ h, Center c H r h := by
  have g : 0 < Sweight r := div_pos hr (by linarith)
  have j : Sweight r < 1 := (div_lt_one (by linarith : 0 < r+2)).mpr (by linarith)
  obtain ⟨h,t,l⟩ := select_field e.field.1 e.field.2 g j (fun n => ws (Fin n) c)
    (fun n hn => by
      let : NeZero n := ⟨hn.ne'⟩
      exact observe_cont _ _ _)
    (fun _ hk => pin e.cpos tendsto_const_nhds super_cont (e.below _ hk))
    (fun _ hk => pin e.cpos tendsto_const_nhds super_cont (e.above _ hk))
  refine ⟨h,t,?_⟩
  filter_upwards [l] with n f
  have a : wp (Fin n) c (h n) = Pweight r := by
    rw [total_color] at f
    have u : Sweight r = 1 - 2 * Pweight r := by
      rw [Sweight,Pweight]; field_simp; ring
    linarith
  exact ⟨a,(balanced ..).trans a,f⟩

theorem Center.tuned (d : ℕ) (q : Center c H (Ratio d c x y s) h) :
    ∀ᶠ n in atTop,
      0 < wp (Fin n) c (h n) ∧ 0 < ws (Fin n) c (h n) ∧
      log (ws (Fin n) c (h n) / wp (Fin n) c (h n)) +
        d * (Cell.edgeS Δ c s.1 s.2 - Cell.edgeC Δ c (zc x y) (wc x y)) = 0 := by
  have p : 0 < Ratio d c x y s := exp_pos _
  filter_upwards [q.2] with n w
  rw [w.1,w.2.2,Pweight,Sweight,div_div_div_cancel_right₀ (by linarith),div_one,
    Ratio,log_exp,exchangeCost]
  exact ⟨by positivity,by positivity,by ring⟩

def target (x y : ℝ) (s : Cell.Spin) (r : ℝ) (g : Point → ℝ) :=
  g (poleP x y) * Pweight r + g (poleM x y) * Pweight r + g (plane s) * Sweight r
def interpolate (x y : ℝ) (s : Cell.Spin) (g : Point → ℝ) (p : Point) :=
  g (poleP x y) * pos p + g (poleM x y) * neg p + g (plane s) * super p

theorem interpolation (e : Meeting c H x y s) (g : Point → ℝ) (a b : Cell.Spin)
    (q : Cell.Minimizes Δ c H a b) : g (a,b) = interpolate x y s g (a,b) := by
  obtain ⟨a₁,a₂,a₃,b₁,b₂,b₃⟩ := endpoints e.gap
  obtain ⟨u,v,w⟩ := plane_color s
  rcases (e.colors _ _).mp q with z|z|z <;> rw [z,interpolate] <;> simp_all only
    [mul_zero,mul_one,zero_add,add_zero]

theorem colors_limit (e : Meeting c H x y s) (q : Center c H r h)
    {g : Point → ℝ} (u : Continuous g) :
    Tendsto (fun n => observe (Fin n) c (h n) g) atTop (𝓝 (target x y s r g)) := by
  have d : Continuous (interpolate x y s g) :=
    ((pos_cont.const_mul _).add (neg_cont.const_mul _)).add (super_cont.const_mul _)
  have k := (pinned_zero (g:=fun p => g p - interpolate x y s g p) e.cpos q.1 (u.sub d)
    (fun a b m => sub_eq_zero.mpr (interpolation e _ a b m))).add_const (target x y s r g)
  rw [zero_add] at k
  refine k.congr' ?_
  filter_upwards [q.2] with n w
  have f : observe (Fin n) c (h n) (interpolate x y s g) = target x y s r g := by
    unfold interpolate target
    rw [observe_add _ _ _ (fun p => g (poleP x y)*pos p + g (poleM x y)*neg p)
      (fun p => g (plane s)*super p),observe_add _ _ _ (fun p => g (poleP x y)*pos p)
      (fun p => g (poleM x y)*neg p),observe_scale _ _ _ _ pos,observe_scale _ _ _ _ neg,
      observe_scale _ _ _ _ super,← wp,← wm,← ws,w.1,w.2.1,w.2.2]
  rw [observe_sub _ _ _ g (interpolate x y s g),f,sub_add_cancel]

end Macro
end HH
