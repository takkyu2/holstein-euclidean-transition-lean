module

public import Holstein.KuboLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

theorem pair_charge (K : ℕ) :
    br (diagonal charge) (pairOp K) = (-2:ℝ) • pairOp K := by
  ext i j
  rw [br_diag,Matrix.smul_apply,smul_eq_mul]
  change (charge i-charge j)*sitePair true K i j = -2*sitePair true K i j
  rw [site_entry]
  split
  · next h => norm_num [charge,h.1,h.2,sign]
  simp

theorem field_charge (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    br (diagonal total) (annihilate X K) = (-2:ℝ) • annihilate X K := by
  have q : diagonal (total : Basis X K → ℝ) = whole X (diagonal charge) :=
    (total_diag X charge).symm
  rw [q,normalized,br_smulR,total_br,pair_charge]
  simp only [whole,loc_scale,← Finset.smul_sum,smul_comm (vol X)⁻¹ (-2:ℝ)]

theorem mean_zero [Nonempty X] (f : Frame w t U) (i : Basis X K) :
    ev (U i) (annihilate X K) = 0 := by
  have m := stationary (ham_sym ..) (f.eigen 0) i (annihilate X K)
  have p := stationary (ham_sym ..) (f.eigen 1) i (annihilate X K)
  rw [ham,zero_smul,sub_zero] at m
  rw [ham,one_smul,br_subL,field_charge,ev_sub,ev_smul,m] at p
  linarith only [p]

theorem uncharged [Nonempty X] (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :
    trace (kernel (ham K w t μ) β * annihilate X K) = 0 := by
  obtain ⟨U,f⟩ := exists_frame K w t
  rw [Macro.kernel_mix (ham_sym ..) (f.eigen μ),Moment.trace_mix]
  simp only [mean_zero f,mul_zero,sum_const_zero]

theorem integrable [Nonempty X] (z : Budget w D) (h : 1 ≤ β) (t μ : ℝ) :
    IntegrableOn (physical w t β μ) (Set.Ioo 0 1) := by
  have v : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Set.Ioo 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  apply Integrable.mono' v
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (strip_cont w t β μ k).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s i
    exact interior z h t μ i
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s i
  rw [Real.norm_eq_abs]
  exact le_of_tendsto (interior z h t μ i).abs
    (Eventually.of_forall fun k => strip_bound _ _ _ _ k (Set.Ioo_subset_Icc_self i))

end Kubo
end HH
