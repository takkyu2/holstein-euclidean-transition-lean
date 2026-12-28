module

public import Holstein.Envelope

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {d m L : ℕ} [NeZero m] [NeZero L] {β t h c : ℝ}

def exactPressure (d m : ℕ) [NeZero m] (c t h : ℝ) :=
  bulk d m t (beta c m t) (field m t h) / scale m t

def remainder (d m : ℕ) (c : ℝ) := (fee d c / (c*m) + rate (Fin m) c)/2

theorem remainder_limit (d : ℕ) (p : 0 < c) :
    Tendsto (fun m => remainder d m c) atTop (𝓝 0) := by
  have g : Tendsto (fun m : ℕ => c * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop p
  simpa only [remainder,add_zero,zero_div] using
    (((g.const_div_atTop (fee d c)).add (rate_limit c)).div_const 2)

theorem uniform_bulk (d m : ℕ) [NeZero m] (hc : 1000000 ≤ c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 4 ≤ beta c m t ∧ ∀ h ∈ Set.Icc 0 (Δ-1/32),
      |exactPressure d m c t h - limitPressure c h| ≤ remainder d m c := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have a : 0 < c := by linarith
  filter_upwards [compare_bulk d m (by linarith : 1 ≤ c),self_mem_nhdsWithin] with t r ht
  refine ⟨r.1,fun h hh => ?_⟩
  obtain ⟨A,B,q⟩ := has_minimum hc hh
  have u := r.2 h (by rw [abs_of_nonneg hh.1]; linarith [hh.2])
  have p := mul_pos a hm
  have g := div_le_div_of_nonneg_right u p.le
  have l : perBulk d m c t h / (c*m) = 2*exactPressure d m c t h := by
    unfold perBulk exactPressure beta
    have v := scale_pos m (Set.mem_Ioi.mp ht)
    field_simp
  rw [← abs_of_pos p,← abs_div,abs_of_pos p,sub_div,l] at g
  have w := (abs_sub_le _ _ _).trans (add_le_add g (isolated_price m a q))
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at w
  unfold remainder
  linarith only [w]

theorem projected_bulk (d : ℕ) (hc : 1000000 ≤ c) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ m in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      4 ≤ beta c m t ∧ ∀ h ∈ Set.Icc 0 (Δ-1/32),
        |exactPressure d m c t h - limitPressure c h| < ε := by
  filter_upwards [(remainder_limit d (by linarith : 0 < c)).eventually_lt_const p] with m a
  intro inst
  exact (uniform_bulk d m hc).mono fun _ q =>
    ⟨q.1,fun x hx => (q.2 x hx).trans_lt a⟩

end Z8
end HH
