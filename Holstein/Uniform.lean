module

public import Holstein.Excitation
public import Holstein.BadHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem sector_bound (hw : Budget w D) (hh : |h| ≤ D) (hb : 4 ≤ β)
    (ht : 2052*D*t^2 ≤ 1) {δ : ℝ} (hδ : Bnd (gain K - J • spinGain K) δ) :
    |logZ (flow K w (t^2) h 0) β - logZ (spin w h) (β*t^2)| ≤
      β*t^2*δ*D*size X + 4*exp (-β/4)*vol X := by
  let A := flow K w (t^2) h 0
  let p := logZ (spin w h) (β*t^2)
  let d := β*t^2*δ*D*size X
  have u : 0 ≤ β := by linarith
  have a : exp (logZ A β) = ∑ i, exp (logZ (piece A i) β) :=
    finite_split (flow_T K w (t^2) h 0) (fun _ _ => diagonal_codes w (t^2) h) β
  have lo : logZ (piece A (floorTag X K)) β ≤ logZ A β := by
    rw [← exp_le_exp,a]
    exact single_le_sum (f:=fun i => exp (logZ (piece A i) β))
      (fun _ _ => (exp_pos _).le) (mem_univ _)
  have hi : logZ A β ≤ p + d + 4*exp (-β/4)*vol X := by
    rw [← exp_le_exp,a,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_tags hb X K) (exp_pos (p+d)).le)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← exp_add,exp_le_exp]
    have r : logZ (piece A i) β - p ≤ d - β/2*priceAll i :=
      price_suppression hw hh u ht hδ i
    linarith
  have lower : p-logZ (piece A (floorTag X K)) β ≤ d := lower_price hw hh u t hδ
  have nn : 0 ≤ 4*exp (-β/4)*vol X :=
    mul_nonneg (by positivity) (by unfold vol; exact mul_nonneg (by norm_num) (size_nn _))
  change |logZ A β - p| ≤ d + _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cutoff_estimate (hw : Budget w D) (hh : |h| ≤ D) (ht : 0 < t)
    (hb : 4 ≤ β) (hg : 1 ≤ β*t^2*D) (hs : 2052*D*t^2 ≤ 1)
    {δ : ℝ} (hδ : Bnd (gain K - J • spinGain K) δ) :
    |logZ (ham K w t (t^2*h)) β - logZ (spin w h) (β*t^2)| ≤
      β * traceRate D * t^3 * size X + 4*exp (-β/4)*vol X + β*t^2*δ*D*size X := by
  exact (abs_sub_le _ (logZ (flow K w (t^2) h 0) β) _).trans
    ((add_le_add (thermal_flow hw hh ht hb hg K)
      (sector_bound hw hh hb hs hδ)).trans_eq (by ring))

theorem zero_error {r a b : ℝ} (p : ∀ δ > 0, r ≤ a + b*δ) : r ≤ a := by
  have q : Tendsto (fun δ => a + b*δ) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa only [id_eq,mul_zero,add_zero] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).const_mul b).const_add a
  exact ge_of_tendsto q (eventually_mem_nhdsWithin.mono fun _ h => p _ h)

theorem log_limit [Nonempty X] (hw : Budget w D) (hb : 1 ≤ β) (t μ : ℝ) :
    Tendsto (fun k => logZ (ham k w t μ) β) atTop (𝓝 (log (partition w t μ β))) := by
  choose R g using fun k => exists_frame k w t
  refine ((partition_limit hw hb g μ).log (partition_pos hw t μ hb).ne').congr'
    (Eventually.of_forall fun k => ?_)
  exact (value (ham_sym ..) ((g k).eigen μ) β).symm

/-- Full thermal pressure at zero flux, after removing the cutoff.
The same constants work for every graph with this degree budget. -/
theorem uniform_projection [Nonempty X] (hw : Budget w D) (hh : |h| ≤ D) (ht : 0 < t)
    (hb : 4 ≤ β) (hg : 1 ≤ β*t^2*D) (hs : 2052*D*t^2 ≤ 1) :
    |log (partition w t (t^2*h) β) - logZ (spin w h) (β*t^2)| ≤
      β * traceRate D * t^3 * size X + 4*exp (-β/4)*vol X := by
  apply zero_error (b:=β*t^2*D*size X)
  intro δ hd
  refine le_of_tendsto ((log_limit hw (by linarith : 1 ≤ β) t (t^2*h)).sub_const _).abs ?_
  filter_upwards [spin_approx hd] with k b
  exact (cutoff_estimate hw hh ht hb hg hs b).trans_eq (by ring)

end Flow
end HH
