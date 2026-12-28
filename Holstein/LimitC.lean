module

public import Holstein.CompareCut

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} {z : Hops X} {F : ∀ k, COp (Basis X k)}

def traceC (w : Edge X → ℝ) (t μ β : ℝ) (z : Hops X)
    (F : ∀ k, COp (Basis X k)) := limUnder atTop (cutZ w t μ β z F)

def partitionC (w : Edge X → ℝ) (t μ β : ℝ) (z : Hops X) :=
  traceC w t μ β z (fun _ => 1)

theorem compatible_one (X : Type) [Fintype X] [DecidableEq X] :
    Compatible (X:=X) (fun _ => 1) := by
  refine ⟨fun _ => unit_id,fun {k l} h => ?_⟩
  ext
  simp [Matrix.one_apply,(grow_inj h).eq_iff]

theorem uniform_cut (hw : Budget w D) (R t μ : ℝ) (b : 0 < β) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ l ≥ k, ∀ z, Allowed z R → ∀ F, Compatible F →
      dist (cutZ w t μ β z F k) (cutZ w t μ β z F l) < ε := by
  let C := perturbation X D R t μ β
  obtain ⟨r,h,g⟩ := ((eventually_gt_atTop 1).and
    ((billC_limit (geometric X (β/2)) C).eventually_lt_const p)).exists
  have y : Tendsto (fun k : ℕ => β*((k:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) b.le)
      (tendsto_natCast_atTop_atTop.const_mul_atTop b)
  filter_upwards [y.eventually (eventually_ge_atTop (max ((2*C*r)^2) (2*r)))] with k e l u z a F f
  exact (cut_price hw a t μ b f h u e).trans_lt g

theorem remove_cut (hw : Budget w D) (a : Allowed z R) (t μ : ℝ) (b : 0 < β)
    (f : Compatible F) :
    Tendsto (cutZ w t μ β z F) atTop (𝓝 (traceC w t μ β z F)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Word.cauchy
  intro i j h l
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [l.eventually (uniform_cut hw R t μ b p)] with x e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact e _ (h x) _ a _ f

theorem uniform_limit (hw : Budget w D) (R t μ : ℝ) (b : 0 < β) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z, Allowed z R → ∀ F, Compatible F →
      dist (cutZ w t μ β z F k) (traceC w t μ β z F) < ε := by
  filter_upwards [uniform_cut hw R t μ b (half_pos p)] with k y z a F f
  refine lt_of_le_of_lt (le_of_tendsto
    (tendsto_const_nhds.dist (remove_cut hw a t μ b f)) ?_) (half_lt_self p)
  filter_upwards [eventually_ge_atTop k] with l u using (y l u z a F f).le

theorem full_bound (hw : Budget w D) (a : Allowed z R) (ht : 0 < t) (hb : 2 ≤ β)
    (H : ℝ) (p : Compatible F) :
    ‖traceC w t (t^2*H) β z F‖ ≤ exp ((β*t^2*(2048*D^2*R^2+|H|)+8)*vol X) :=
  le_of_tendsto (remove_cut hw a t _ (by linarith : 0 < β) p).norm
    (Eventually.of_forall fun k => low_temperature hw a ht hb H (p.1 k))

end Product
end HH
