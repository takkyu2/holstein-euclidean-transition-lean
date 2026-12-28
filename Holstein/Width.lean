module

public import Holstein.TestField

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {c H x y r B δ : ℝ} {s : Cell.Spin} {f : ℕ → ℝ}


def TestWidth (d : ℕ) (c r δ B : ℝ) :=
  0 < B ∧
  1 + 2*fee d c - log (Pweight r) < 2*B*δ ∧
  1 + 2*fee d c - log (Sweight r) < 2*B*δ

theorem test_width (d : ℕ) (c r : ℝ) (u : 0 < δ) : ∃ B, TestWidth d c r δ B := by
  obtain ⟨B,h⟩ := exists_gt (max 0 (max ((1 + 2*fee d c - log (Pweight r)) / (2*δ))
    ((1 + 2*fee d c - log (Sweight r)) / (2*δ))))
  obtain ⟨l,a,b⟩ := (max_lt_iff.mp h).imp_right max_lt_iff.mp
  rw [div_lt_iff₀ (by positivity)] at a b
  exact ⟨B,l,by linarith,by linarith⟩

variable {d m : ℕ} [NeZero m] {t k : ℝ}

theorem small_occupancy (e : Meeting c H x y s) (hr : 0 < r) (w : TestWidth d c r δ B)
    (a : targetAt d c k x y s r (-B) m t) (n : ℕ) :
    excessAt d m c t (testField c k (-B) m) n < zc x y + δ := by
  have i := low_response x y s hr (-B*jump x y s)
  rw [← mul_assoc,mul_div_cancel_right₀ _ e.jump_pos.ne'] at i
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*B from by have := w.1;positivity)
  linarith only [a n,i,w.2.1]

theorem large_occupancy (e : Meeting c H x y s) (hr : 0 < r) (w : TestWidth d c r δ B)
    (a : targetAt d c k x y s r B m t) (n : ℕ) :
    s.1 - δ < excessAt d m c t (testField c k B m) n := by
  have i := high_response e hr (B*jump x y s)
  rw [← mul_assoc,mul_div_cancel_right₀ _ e.jump_pos.ne'] at i
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*B from by have := w.1;positivity)
  linarith only [a n,i,w.2.2]

def Window (d m : ℕ) [NeZero m] (c t k B lo hi : ℝ) :=
  0 < t ∧ 4 ≤ beta c m t ∧ 0 < testField c k (-B) m ∧ testField c k B m < Δ ∧
  (∀ n h, h ≤ testField c k (-B) m → excessAt d m c t h n < lo) ∧
  ∀ n h, testField c k B m ≤ h → hi < excessAt d m c t h n

theorem crossover (d : ℕ) (hc : 1 ≤ c) (e : Meeting c H x y s) (q : Center c H r f)
    (hr : 0 < r) (w : TestWidth d c r δ B) :
    ∀ᶠ m in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      Window d m c t (f m) B (zc x y + δ) (s.1 - δ) := by
  filter_upwards [tested d hc e q hr (-B),tested d hc e q hr B,
    (test_limit e.cpos q.1 (-B)).eventually_const_lt e.field.1,
    (test_limit e.cpos q.1 B).eventually_lt_const e.field.2] with m a b g j
  intro inst
  filter_upwards [a,b,compare_cell d m hc,self_mem_nhdsWithin] with t u v h ht
  have l := monotone_read d m (Set.mem_Ioi.mp ht) (by linarith [h.1] : 1 ≤ beta c m t)
  refine ⟨ht,h.1,g,by linarith,fun n _ i => ?_,fun n _ i => ?_⟩
  · exact ((l n).monotone i).trans_lt (small_occupancy e hr w u n)
  · exact (large_occupancy e hr w v n).trans_le ((l n).monotone i)

end Z8
end HH
