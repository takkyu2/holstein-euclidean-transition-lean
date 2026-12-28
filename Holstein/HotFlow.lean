module

public import Holstein.ThermalCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem one_step (hw : Budget w D) (hs : s ∈ Set.Icc 0 (t^2)) (hx : x ∈ Set.Icc 0 t)
    (hy : |y-x| ≤ t^2) (hb : 0 ≤ β)
    {v : Vec (Basis X K)} (hu : mass v = 1)
    (z : ev v (br (flow K w s h x) (rotate K w)) = 0) :
    β * ev v (flow K w s h y) - β * ev v (flow K w s h x) ≤
      (β * |y-x| * localRate D) * cost v +
        β * |y-x| * ((36864*D^2+256*D)*t^2*size X) := by
  rw [← mul_sub]
  have b := slope_bound hw hs hx hu z
  have a := le_abs_self ((x-y) * (ev v (kinetic K w) - 2*x*ev v (bonus K w)) +
    (y-x)^2 * ev v (bonus K w))
  have e : ev v (flow K w s h y) - ev v (flow K w s h x) =
      (x-y) * (ev v (kinetic K w) - 2*x*ev v (bonus K w)) +
        (y-x)^2 * ev v (bonus K w) := by rw [flow_value,flow_value];ring
  rw [e]
  have r := a.trans (abs_add_le ..)
  rw [abs_mul,abs_sub_comm x y,abs_mul,abs_pow,sq |y-x|] at r
  have q := r.trans (add_le_add (mul_le_mul_of_nonneg_left b (abs_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) (hw.bonus_le hu)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (sq_nonneg _))))
  exact (mul_le_mul_of_nonneg_left q hb).trans_eq (by ring)

theorem log_step (hw : Budget w D) (hh : |h| ≤ D) (hs : s ∈ Set.Icc 0 (t^2))
    (hx : x ∈ Set.Icc 0 t) (hy : |y-x| ≤ t^2) (hb : 4 ≤ β) (hg : 1 ≤ β*t^2*D)
    (K : ℕ) :
    logZ (flow K w s h x) β - logZ (flow K w s h y) β ≤
      |y-x| * (β * traceRate D * t^2 * size X) := by
  obtain ⟨U,a⟩ := resolves_sym (flow_T K w s h x)
  have p : 0 ≤ β := by linarith
  have u := variational (flow_T ..) a β β (flow K w s h y) (flow_T ..)
  have b := u.trans (linear (fun i => (prob_pos _ _ _ i).le) (prob_sum ..)
    (fun i => one_step hw hs hx hy p (a.1.mass_eq i)
      (stationary (flow_T ..) a i (rotate K w))))
  have hd := hw.pos
  have c : 0 ≤ β * |y-x| * localRate D := by unfold localRate; positivity
  have v := mul_le_mul_of_nonneg_left (mean_cost hw hh hs hx hb hg a) c
  refine b.trans ((add_le_add_left v _).trans_eq ?_)
  unfold traceRate
  ring

theorem thermal_flow (hw : Budget w D) (hh : |h| ≤ D) (ht : 0 < t)
    (hb : 4 ≤ β) (hg : 1 ≤ β*t^2*D) (K : ℕ) :
    |logZ (ham K w t (t^2*h)) β - logZ (flow K w (t^2) h 0) β| ≤
      β * traceRate D * t^3 * size X := by
  let f := fun x => logZ (flow K w (t^2) h x) β
  let C := β * traceRate D * t^2 * size X
  have hs : t^2 ∈ Set.Icc 0 (t^2) := ⟨sq_nonneg _,le_rfl⟩
  have a : f t - f 0 ≤ (t-0)*C := by
    refine subdivide f ht.le (pow_pos ht 2) ?_
    intro x hx y hy hxy hδ
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy),abs_sub_comm]
    exact log_step hw hh hs hy (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hδ) hb hg K
  have b : -f t - -f 0 ≤ (t-0)*C := by
    refine subdivide (fun x => -f x) ht.le (pow_pos ht 2) ?_
    intro x hx y _ hxy hδ
    rw [neg_sub_neg,← abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact log_step hw hh hs hx (by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hδ) hb hg K
  have e : flow K w (t^2) h t = ham K w t (t^2*h) := by simp [flow,ham]
  rw [← e]
  change |f t - f 0| ≤ _
  unfold C at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Flow
end HH
