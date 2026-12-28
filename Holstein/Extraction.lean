module

public import Holstein.Latent

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Macro Wall Wall.Model Tri

variable {d m N : ℕ} [NeZero m] {c H x y k u t q z : ℝ} {s : Cell.Spin}

theorem location (p : Meeting c H x y s) (a : 1 ≤ c) (hm : 100000 ≤ m) (j : u ∈ zone (32*c)) :
    |tunedField (Fin m) c k (jump x y s) u - k| ≤ 1/32 := by
  have q : 3/2 ≤ jump x y s := by linarith [p.q_bound.1]
  have h := p.cpos
  have b : 100000 ≤ size (Fin m) := by simpa [size] using (show (100000:ℝ) ≤ m by exact_mod_cast hm)
  have l : 0 < jump x y s := by linarith
  rw [tunedField,add_sub_cancel_left,abs_div,
    abs_of_pos (mul_pos (mul_pos h (size_pos _)) l),div_le_iff₀ (by positivity)]
  have f : |u| ≤ 100*(1+32*c) := abs_le.mpr j
  have g := mul_le_mul_of_nonneg_left b h.le
  linarith only [f,g,a,mul_le_mul_of_nonneg_left q (mul_nonneg h.le (size_pos (Fin m)).le)]

theorem extraction [NeZero N] (p : Meeting c H x y s) (hc : 1000000 ≤ c)
    (i : 2 ≤ d) (v : d ≤ 3) (hm : 100000 ≤ m) (ht : 0 < t)
    (hb : 1 ≤ beta c m t) (b : 1 ≤ k)
    (E : ∀ n : ℕ, Correction d N (n+3)) (a : ℕ → ℝ)
    (e : ∀ n, Tri.Small c (E n))
    (matchZ : ∀ n, ∀ u ∈ zone (32*c),
      perCell d m c t (tunedField (Fin m) c k (jump x y s) u) n =
        (ensemble p (E n) u).pressure + a n + (2*zc x y/jump x y s)*u) :
    ∃ u ∈ Wall.Model.middle (32*c),
      DensityStep d m c t (atTilt m c k t (jump x y s) u) (zc x y) s.1 := by
  have g (u : ℝ) (j : u ∈ zone (32*c)) :
      Tendsto (fun n => (ensemble p (E n) u).pressure + a n) atTop
        (𝓝 (residual d m c k t (jump x y s) (zc x y) u)) := by
    refine ((perCell_limit d m t (tunedField (Fin m) c k (jump x y s) u) hb).sub_const
      (2*zc x y/jump x y s*u)).congr' (Eventually.of_forall fun n => ?_)
    exact sub_eq_of_eq_add (matchZ n u j)
  obtain ⟨u,j,r⟩ := Cubic.limit i v (fun n => ensemble p (E n))
    (fun n => cubic p hc v (e n)) a g
  have f := location (k:=k) p (by linarith) hm ((cubic p hc v (e 0)).field.core j)
  refine ⟨u,j,latent p hc ht hb j ?_ r⟩
  exact mul_pos (scale_pos m ht) (by linarith only [(abs_le.mp f).1,b])

end Z8
end HH
