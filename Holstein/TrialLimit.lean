module

public import Holstein.Corrected

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

theorem squeeze {α : Type} {l : Filter α} {f g : α → ℝ} (h : Tendsto g l (𝓝 0))
    (e : ∀ᶠ p in l, |f p| ≤ g p) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [e,h.eventually_lt_const hε] with p q r
  simpa only [Real.dist_eq,sub_zero] using q.trans_lt r

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}
variable {v : Vec (Spins X)}

theorem rotation_bound (hw : Budget w D) (K : ℕ) :
    Bnd (rotate K w) (16*D*size X) := by
  refine (Bnd.sum (s:=univ) (fun e _ => ((lift_bound K).JW' e).smul (w e))).mono ?_
  simp only [abs_of_nonneg (hw.2.1.1 _),← Finset.sum_mul]
  linarith [hw.2.1.total]

theorem bounded_up (hw : Budget w D) (hv : mass v = 1) (K : ℕ) :
    mass (raised K w v) ≤ (16*D*size X)^2 :=
  ((rotation_bound hw K).sq (low K v)).trans_eq (by rw [low_norm,hv,mul_one])

theorem correction_mass (hw : Budget w D) (hv : mass v = 1) :
    Tendsto (fun p => mass (corrected p.2 w p.1 v)) joint (𝓝 1) := by
  have r : Tendsto (fun p => p.1^2 * (16*D*size X)^2) joint (𝓝 0) := by
    simpa using ((vanishes.pow 2).mul_const ((16*D*size X)^2))
  have g : Tendsto (fun p => p.1^2 * mass (raised p.2 w v)) joint (𝓝 0) := by
    apply squeeze r
    exact Eventually.of_forall fun p => by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (mass_nonneg _))]
      exact mul_le_mul_of_nonneg_left (bounded_up hw hv _) (sq_nonneg _)
  simp_rw [normal_mass _ _ _ hv]
  simpa only [add_zero] using g.const_add 1

theorem raised_limit (hw : Budget w D) (hv : mass v = 1) (h : ℝ) :
    Tendsto (fun p => ev (raised p.2 w v) (remainder p.2 w p.1 (p.1^2*h))) joint (𝓝 0) := by
  have g : Tendsto (fun p => allowance X D p.1 (p.1^2*h) * (16*D*size X)^2) joint (𝓝 0) := by
    simpa [allowance] using (((((vanishes.abs.const_mul (8*D)).add
      ((vanishes.pow 2).mul_const h).abs).mul_const (vol X)).mul_const ((16*D*size X)^2)))
  apply squeeze g
  exact Eventually.of_forall fun p => ((control hw p.2 p.1 (p.1^2*h)).expect _).trans
    (mul_le_mul_of_nonneg_left (bounded_up hw hv _) (control hw p.2 p.1 (p.1^2*h)).1)

theorem spin_limit (hw : Budget w D) (hv : mass v = 1) (h : ℝ) :
    Tendsto (fun K => -score w h (low K v)) atTop (𝓝 (ev v (spin w h))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have p : Tendsto (fun δ : ℝ => δ*D*size X) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).mul_const D).mul_const (size X))
  obtain ⟨δ,hδ,q⟩ := (eventually_mem_nhdsWithin.and (p.eventually_lt_const hε)).exists
  filter_upwards [spin_approx hδ] with K a
  rw [Real.dist_eq,neg_sub_left,abs_neg,add_comm]
  exact (low_score hw v hv h a).trans_lt q

theorem trial_energy (hw : Budget w D) (hv : mass v = 1) (h : ℝ) :
    Tendsto (fun p => ev (corrected p.2 w p.1 v) (microMat w h p)/p.1^2) joint
      (𝓝 (ev v (spin w h))) := by
  have g := ((spin_limit hw hv h).comp (tendsto_snd (f:=𝓝[>] (0:ℝ)))).sub (raised_limit hw hv h)
  rw [sub_zero] at g
  refine g.congr' ?_
  filter_upwards [positive] with p hp
  simp only [microMat,Function.comp_apply,energy_identity,remainder,ev_add,ev_smul]
  field_simp
  ring

end Flow
end HH
