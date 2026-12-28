module

public import Holstein.LongTilt

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def symmTest (g : Point → ℝ) (p : Point) := (1/2) * (g p + g p.swap)

theorem symm_avg (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g : Point → ℝ) :
    observe X c h (symmTest g) = observe X c h g := by
  unfold symmTest
  rw [observe_scale _ _ _ _ (fun p => g p + g p.swap),observe_add _ _ _ g
    (fun p => g p.swap),observe_sw];ring

def pureValue (x y : ℝ) (s : Cell.Spin) (a : Bool) (g : Point → ℝ) :=
  if a then g (plane s) else symmTest g (poleP x y)

variable {c H x y r : ℝ} {s : Cell.Spin} {h z : ℕ → ℝ}

theorem far_value (e : Meeting c H x y s) (a : Bool) (g : Point → ℝ)
    (u v : Cell.Spin) (f : Cell.Minimizes Δ c H u v) :
    symmTest g (u,v) - (pureValue x y s (!a) g - pureValue x y s a g) * bad x y s a (u,v) =
    pureValue x y s a g := by
  obtain ⟨_,_,_,g₁,g₂,g₃⟩ := colors_at e a
  have p : symmTest g (poleM x y) = symmTest g (poleP x y) := by
    simp only [symmTest,poleM,poleP,Prod.swap_prod_mk]
    ring
  have b : symmTest g (plane s) = g (plane s) := by
    simp only [symmTest,plane,Prod.swap_prod_mk]
    ring
  rcases (e.colors _ _).mp f with l|l|l <;> rw [l] <;> cases a <;>
    simp [pureValue,g₁,g₂,g₃,p,b]

theorem far_limit (e : Meeting c H x y s) (q : Center c H r h) (hr : 0 < r)
    (a : Bool) (t : Tendsto z atTop atTop) (w : Tendsto (far h z c x y s a) atTop (𝓝 H))
    {g : Point → ℝ} (u : Continuous g) :
    Tendsto (fun n => observe (Fin n) c (far h z c x y s a n) g) atTop
      (𝓝 (pureValue x y s a g)) := by
  let d := pureValue x y s (!a) g - pureValue x y s a g
  have b : Continuous (symmTest g) := (u.add (u.comp continuous_swap)).const_mul _
  have l := pin (g:=fun p => symmTest g p - d * bad x y s a p) e.cpos w
    (b.sub ((bad_cont ..).const_mul d)) (far_value e a g)
  have k := l.add ((exclude_other e q hr a t).const_mul d)
  rw [mul_zero,add_zero] at k
  refine k.congr' (Eventually.of_forall fun n => ?_)
  rw [observe_sub _ _ _ (symmTest g) (fun p => d * bad x y s a p),
    observe_scale _ _ _ d (bad x y s a),sub_add_cancel,symm_avg]

end Macro
end HH
