module

public import Holstein.Moving

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {c H x y r : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ} {l : ℝ}

def tiltedValue (x y : ℝ) (s : Cell.Spin) (r l : ℝ) (g : Point → ℝ) :=
  (g (poleP x y) + g (poleM x y) + exp l * r * g (plane s)) / (2 + exp l * r)

theorem shift_center (e : Meeting c H x y s) (q : Center c H r h) (hr : 0 < r)
    (t : Tendsto ℓ atTop (𝓝 l)) {g : Point → ℝ} (a : Continuous g) :
    Tendsto (fun n => observe (Fin n) c
      (tunedField (Fin n) c (h n) (jump x y s) (ℓ n)) g) atTop
      (𝓝 (tiltedValue x y s r l g)) := by
  have u := center_response (g:=fun _ => 1) e q t continuous_const
  have d : 0 < exp (l * (x+y) / jump x y s) *
        (1 * Pweight r + 1 * Pweight r + exp l * 1 * Sweight r) := by
    unfold Pweight Sweight;positivity
  have w := (center_response e q t a).div u d.ne'
  have b : ∀ q a, shifted q a (fun _ => 1) = tiltZ q a := fun _ _ =>
    funext fun _ => mul_one _
  simp only [b] at w
  have i := (exp_pos (l * (x+y) / jump x y s)).ne'
  rw [mul_div_mul_left _ _ i,show
      (g (poleP x y) * Pweight r + g (poleM x y) * Pweight r +
        exp l * g (plane s) * Sweight r) /
        (1 * Pweight r + 1 * Pweight r + exp l * 1 * Sweight r) =
      tiltedValue x y s r l g by
        unfold Pweight Sweight tiltedValue
        field_simp
        ring] at w
  refine w.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (tilted_average _ e.cpos _ _ _ _).symm

theorem center_law (d : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s h, Meeting c H x y s ∧ Center c H (Ratio d c x y s) h ∧
      (∀ᶠ n in atTop,
        0 < wp (Fin n) c (h n) ∧ 0 < ws (Fin n) c (h n) ∧
        log (ws (Fin n) c (h n) / wp (Fin n) c (h n)) +
          d * (Cell.edgeS Δ c s.1 s.2 - Cell.edgeC Δ c (zc x y) (wc x y)) = 0) ∧
      ∀ ℓ : ℕ → ℝ, ∀ l, Tendsto ℓ atTop (𝓝 l) → ∀ g : Point → ℝ, Continuous g →
      Tendsto (fun n => observe (Fin n) c
        (tunedField (Fin n) c (h n) (jump x y s) (ℓ n)) g) atTop
        (𝓝 (tiltedValue x y s (Ratio d c x y s) l g)) := by
  obtain ⟨H,x,y,s,e⟩ := meeting_exists c hc
  have u : 0 < Ratio d c x y s := exp_pos _
  obtain ⟨h,k⟩ := select_center e u
  exact ⟨H,x,y,s,h,e,k,k.tuned d,fun _ _ t _ a => shift_center e k u t a⟩

end Macro
end HH
