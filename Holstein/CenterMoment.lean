module

public import Holstein.MomentLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace


variable {c H x y r : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ} {l : ℝ} {g : Cell.Spin → ℝ}

def atTilt (c x y : ℝ) (s : Cell.Spin) (h ℓ : ℕ → ℝ) (n : ℕ) :=
  tunedField (Fin n) c (h n) (jump x y s) (ℓ n)

theorem tilt_near (e : Meeting c H x y s) (q : Center c H r h) (t : Tendsto ℓ atTop (𝓝 l)) :
    Tendsto (atTilt c x y s h ℓ) atTop (𝓝 H) := by
  have v := (((size_limit.const_mul_atTop e.cpos).atTop_mul_const e.jump_pos).inv_tendsto_atTop)
  have j := q.1.add (t.mul v)
  rw [mul_zero,add_zero] at j
  unfold atTilt tunedField
  simpa only [Pi.inv_apply,div_eq_mul_inv] using j

theorem static_center (e : Meeting c H x y s) (q : Center c H r h)
    (u : Continuous g) (d : Masked g) (w : Text) :
    Tendsto (fun n => wordValue (Fin n) c (h n) g w) atTop (𝓝 (target x y s r (test g w))) := by
  have k := (word_approx (crossing e) q.1 u d w).add (colors_limit e q (test_cont u w))
  simpa only [sub_add_cancel,zero_add] using k

theorem displaced (e : Meeting c H x y s) (q : Center c H r h) (p : 0 < r)
    (t : Tendsto ℓ atTop (𝓝 l)) (u : Continuous g) (d : Masked g) (w : Text) :
    Tendsto (fun n => wordValue (Fin n) c (atTilt c x y s h ℓ n) g w)
      atTop (𝓝 (tiltedValue x y s r l (test g w))) := by
  have k := (word_approx (crossing e) (tilt_near e q t) u d w).add
    (shift_center e q p t (test_cont u w))
  simpa only [atTilt,sub_add_cancel,zero_add] using k

theorem static_far (e : Meeting c H x y s) (q : Center c H r h) (p : 0 < r) (a : Bool)
    (t : Tendsto ℓ atTop atTop) (b : Tendsto (far h ℓ c x y s a) atTop (𝓝 H))
    (u : Continuous g) (d : Masked g) (w : Text) :
    Tendsto (fun n => wordValue (Fin n) c (far h ℓ c x y s a n) g w)
      atTop (𝓝 (pureValue x y s a (test g w))) := by
  have k := (word_approx (crossing e) b u d w).add
    (far_limit e q p a t b (test_cont u w))
  simpa only [sub_add_cancel,zero_add] using k

theorem fixed_moments (d : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s h, Meeting c H x y s ∧ Center c H (Ratio d c x y s) h ∧
      ∀ ℓ : ℕ → ℝ, ∀ l, Tendsto ℓ atTop (𝓝 l) →
      ∀ g : Cell.Spin → ℝ, Continuous g → Masked g → ∀ w : Text,
      Tendsto (fun n => wordValue (Fin n) c (atTilt c x y s h ℓ n) g w)
        atTop (𝓝 (tiltedValue x y s (Ratio d c x y s) l (test g w))) := by
  obtain ⟨H,x,y,s,h,e,q,_⟩ := center_law d c hc
  exact ⟨H,x,y,s,h,e,q,fun _ _ t _ u b => displaced e q (exp_pos _) t u b⟩

end Moment
end HH
