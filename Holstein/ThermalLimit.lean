module

public import Holstein.Uniform

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

def joint : Filter (ℝ × ℕ) := 𝓝[>] 0 ×ˢ atTop

theorem positive : ∀ᶠ p in joint, 0 < p.1 :=
  tendsto_fst.eventually (eventually_mem_nhdsWithin (s:=Set.Ioi 0))

theorem vanishes : Tendsto (fun p : ℝ × ℕ => p.1) joint (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem cold {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => b/t^2) (𝓝[>] 0) atTop := by
  have z : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,eventually_mem_nhdsWithin.mono fun _ e => sq_pos_of_pos e⟩
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).pow 2)
  simp only [div_eq_mul_inv]
  exact z.inv_tendsto_nhdsGT_zero.const_mul_atTop hb

theorem cold_tail {α : Type} {l : Filter α} {f : α → ℝ} (hf : Tendsto f l atTop) :
    Tendsto (fun i => exp (-f i/4)) l (𝓝 0) := by
  simp only [neg_div,Real.exp_neg]
  exact (Real.tendsto_exp_atTop.comp (hf.atTop_div_const (by norm_num : (0:ℝ) < 4))).inv_tendsto_atTop

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

omit [DecidableEq X] in
theorem enlarge {D' : ℝ} (hw : Budget w D) (h : D ≤ D') : Budget w D' := by
  have r {w' : Edge X → ℝ} (q : Rows w' D) : Rows w' D' :=
    ⟨q.1,fun i => (q.2.1 i).trans h,fun i => (q.2.2 i).trans h⟩
  exact ⟨hw.1.trans h,r hw.2.1,r hw.2.2⟩

def microMat (w : Edge X → ℝ) (h : ℝ) (p : ℝ × ℕ) :=
  ham p.2 w p.1 (p.1^2*h)

theorem joint_log_aux (hw : Budget w D) (hh : |h| ≤ D) {b : ℝ} (hb : 0 < b)
    (hg : 1 ≤ b*D) :
    Tendsto (fun p : ℝ × ℕ => logZ (microMat w h p) (b/p.1^2)) joint
      (𝓝 (logZ (spin w h) b)) := by
  have hd := hw.pos
  have a := (cold hb).comp (tendsto_fst (g:=atTop (α:=ℕ)))
  have c : Tendsto (fun p : ℝ × ℕ =>
      b*traceRate D*p.1*size X + 4*exp (-(b/p.1^2)/4)*vol X) joint (𝓝 0) := by
    simpa [Function.comp_def] using
      (((vanishes.const_mul (b*traceRate D)).mul_const (size X)).add
        (((cold_tail a).const_mul 4).mul_const (vol X)))
  have q : Tendsto (fun p : ℝ × ℕ => 2052*D*p.1^2) joint (𝓝 0) := by
    simpa using ((vanishes.pow 2).const_mul (2052*D))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,l⟩ : ∃ δ > 0, b*δ*D*size X < ε/2 := by
    have s : Tendsto (fun z : ℝ => b*z*D*size X) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((((tendsto_id.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).const_mul b).mul_const D).mul_const (size X))
    exact (eventually_mem_nhdsWithin.and (s.eventually_lt_const (half_pos hε))).exists
  filter_upwards [positive,c.eventually_lt_const (half_pos hε),
    q.eventually_lt_const zero_lt_one, a.eventually (eventually_ge_atTop 4),
    tendsto_snd.eventually (spin_approx hδ)] with p ht u z g k
  have e := div_mul_cancel₀ b (pow_pos ht 2).ne'
  have r := cutoff_estimate hw hh ht g (by rw [Function.comp_apply,e];exact hg) z.le k
  simp only [Function.comp_apply] at r
  rw [e,show b / p.1^2*traceRate D*p.1^3 = b*traceRate D*p.1 by field_simp] at r
  rw [Real.dist_eq]
  exact r.trans_lt (by linarith)

theorem joint_log (hw : Budget w D) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun p : ℝ × ℕ => logZ (microMat w h p) (b/p.1^2)) joint
      (𝓝 (logZ (spin w h) b)) := by
  exact joint_log_aux (enlarge hw (le_max_left D (max |h| (1/b))))
    ((le_max_left _ _).trans (le_max_right _ _)) hb (by
      rw [mul_comm,← div_le_iff₀ hb]
      exact (le_max_right _ _).trans (le_max_right _ _))

end Flow
end HH
