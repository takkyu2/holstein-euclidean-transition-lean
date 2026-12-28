module

public import Holstein.FiniteTilt

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {c H x y r B δ : ℝ} {s : Cell.Spin} {f : ℕ → ℝ}

def testField (c k B : ℝ) (m : ℕ) := k + B/(c*m)

theorem test_eq (c k B : ℝ) {q : ℝ} (hq : 0 < q) (m : ℕ) :
    tunedField (Fin m) c k q (B*q) = testField c k B m := by
  rw [tunedField,mul_div_mul_right _ _ hq.ne',testField]
  simp [size]

theorem test_limit (hc : 0 < c) (a : Tendsto f atTop (𝓝 H)) (B : ℝ) :
    Tendsto (fun m => testField c (f m) B m) atTop (𝓝 H) := by
  have g : Tendsto (fun m : ℕ => c * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  simpa only [testField,add_zero] using a.add (g.const_div_atTop B)

theorem valid_test (e : Meeting c H x y s) (a : Tendsto f atTop (𝓝 H)) :
    ∀ᶠ m in atTop, 0 < f m ∧ |f m| ≤ Δ := by
  filter_upwards [a.eventually_const_lt e.field.1,a.eventually_lt_const e.field.2] with m p q
  exact ⟨p,by rw [abs_of_pos p];linarith⟩

def targetAt (d : ℕ) (c H x y : ℝ) (s : Cell.Spin) (r B : ℝ)
    (m : ℕ) [NeZero m] (t : ℝ) :=
  ∀ n, tiltValue x y s r (B*jump x y s) - 1 - 2*fee d c <
    2*B*excessAt d m c t (testField c H B m) n

theorem tested (d : ℕ) (hc : 1 ≤ c) (e : Meeting c H x y s) (q : Center c H r f)
    (hr : 0 < r) (B : ℝ) :
    ∀ᶠ m in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      targetAt d c (f m) x y s r B m t := by
  let l := B * jump x y s
  have w := (response_limit e q hr l).eventually_const_lt (sub_one_lt _)
  filter_upwards [w,valid_test e q.1,valid_test e (test_limit e.cpos q.1 B)] with m hm h g
  intro inst
  filter_upwards [compare_cell d m hc,self_mem_nhdsWithin] with t a u
  intro n
  have i := tangent d m (Set.mem_Ioi.mp u) (by linarith [a.1] : 1 ≤ beta c m t)
    n (f m) l _ e.jump_pos
  have p := (abs_le.mp (a.2 (f m) h.2 n)).2
  have k := (abs_le.mp (a.2 _ g.2 n)).1
  have v : 2*l/jump x y s = 2*B := by
    rw [show l = B*jump x y s by rfl,← mul_assoc,mul_div_cancel_right₀ _ e.jump_pos.ne']
  dsimp only [change] at hm
  dsimp only at i
  rw [v,test_eq _ _ B e.jump_pos] at i
  rw [test_eq _ _ B e.jump_pos] at hm
  change tiltValue x y s r l - 1 - 2*fee d c < _
  linarith only [hm,k,p,i]

end Z8
end HH
