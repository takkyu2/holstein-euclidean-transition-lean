module

public import Holstein.ColorTilt

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {L : Type} [TopologicalSpace L] {f : L → Point → ℝ} {u : ℕ → L} {z : L}

theorem uniform_on_states (a : Continuous (fun p : L × Point => f p.1 p.2))
    (t : Tendsto u atTop (𝓝 z)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ states, |f (u n) p - f z p| < ε := by
  have b : Continuous (fun p => f z p) :=
    a.comp (continuous_const.prodMk continuous_id)
  let s := {p : L × Point | |f p.1 p.2 - f z p.2| < ε}
  have c : IsOpen s := isOpen_lt (a.sub (b.comp continuous_snd)).abs continuous_const
  have w : ({z} : Set L) ×ˢ states ⊆ s := by
    rintro ⟨i,p⟩ ⟨rfl : i = z,_⟩
    simp [s,he]
  obtain ⟨v,w,hv,_,g,k,o⟩ := generalized_tube_lemma isCompact_singleton states_compact c w
  filter_upwards [t.eventually (hv.mem_nhds (g (Set.mem_singleton z)))] with n hn
  intro p hp
  exact o (a:=(u n,p)) ⟨hn,k hp⟩

theorem close_test (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (c h : ℝ) {g j : Point → ℝ} {ε : ℝ} (b : ∀ p ∈ states, |g p - j p| ≤ ε) :
    |observe X c h g - observe X c h j| ≤ ε := by
  rw [← observe_sub,observe,onGrid]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i : Double X, sample c h i * ε := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (sample_nn ..)]
      exact mul_le_mul_of_nonneg_left (b _ ⟨in_disk _,in_disk _⟩) (sample_nn ..)
    _ = _ := by rw [← Finset.sum_mul,sample_sum,one_mul]

variable {c H x y r : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}

theorem moving (a : Continuous (fun p : L × Point => f p.1 p.2))
    (t : Tendsto u atTop (𝓝 z)) (h : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun n => observe (Fin n) c (h n) (f (u n)) -
      observe (Fin n) c (h n) (f z)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_gt_atTop 0,uniform_on_states a t (half_pos he)] with n hn b
  let : NeZero n := ⟨hn.ne'⟩
  rw [Real.dist_eq,sub_zero]
  exact (close_test _ _ _ (fun p hp => (b p hp).le)).trans_lt (half_lt_self he)

theorem moving_center (e : Meeting c H x y s) (q : Center c H r h)
    (a : Continuous (fun p : L × Point => f p.1 p.2)) (t : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun n => observe (Fin n) c (h n) (f (u n))) atTop
      (𝓝 (target x y s r (f z))) := by
  have b : Continuous (f z) := a.comp (continuous_const.prodMk continuous_id)
  simpa only [sub_add_cancel,zero_add] using
    (moving a t h c).add (colors_limit e q b)

theorem center_response (e : Meeting c H x y s) (q : Center c H r h)
    {ℓ : ℕ → ℝ} {l : ℝ} (t : Tendsto ℓ atTop (𝓝 l))
    {g : Point → ℝ} (a : Continuous g) :
    Tendsto (fun n => observe (Fin n) c (h n) (shifted (jump x y s) (ℓ n) g)) atTop
      (𝓝 (exp (l * (x+y) / jump x y s) *
        (g (poleP x y) * Pweight r + g (poleM x y) * Pweight r +
        exp l * g (plane s) * Sweight r))) := by
  rw [← shift_target e]
  refine moving_center (f:=fun b => shifted (jump x y s) b g) e q ?_ t
  unfold shifted tiltZ zsum
  fun_prop

end Macro
end HH
