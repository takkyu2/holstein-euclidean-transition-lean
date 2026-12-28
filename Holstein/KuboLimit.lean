module

public import Holstein.KuboKernels

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

def physical (w : Edge X → ℝ) (t β μ s : ℝ) :=
  limUnder atTop (fun K => strip w t β μ K s)

def cut (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :=
  β * vol X * ∫ s in Set.Ioo (0:ℝ) 1, strip w t β μ K s

def susceptibility (w : Edge X → ℝ) (t β μ : ℝ) :=
  β * vol X * ∫ s in Set.Ioo (0:ℝ) 1, physical w t β μ s

variable [Nonempty X] {s : ℝ}

theorem interior (z : Budget w D) (h : 1 ≤ β) (t μ : ℝ) (p : s ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun K => strip w t β μ K s) atTop (𝓝 (physical w t β μ s)) := by
  have hb := zero_lt_one.trans_le h
  obtain ⟨a,g⟩ := token_limit z t μ (mul_pos (sub_pos.mpr p.2) hb) (mul_pos p.1 hb)
  refine tendsto_nhds_limUnder ⟨a.re / partition w t μ β,?_⟩
  have l : Tendsto (fun k => (token w t μ ((1-s)*β) (s*β) k).re) atTop (𝓝 a.re) :=
    (Complex.continuous_re.tendsto _).comp g
  refine (l.div (positive_limit z hb t μ) (partition_pos z t μ h).ne').congr (fun K => ?_)
  simp only [token,Complex.ofReal_re]
  rfl

omit [Nonempty X] in
theorem strip_cont (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :
    Continuous (strip w t β μ K) := band_cont (ham_sym ..) _ _

theorem remove (z : Budget w D) (h : 1 ≤ β) (t μ : ℝ) :
    Tendsto (cut w t β μ) atTop (𝓝 (susceptibility w t β μ)) := by
  have v : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Set.Ioo 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  unfold cut susceptibility
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun _ => 2)
    (fun k => (strip_cont _ _ _ _ k).aestronglyMeasurable) v ?_ ?_)
  · intro k
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with s hs
    exact (Real.norm_eq_abs _).trans_le (strip_bound _ _ _ _ _ (Set.Ioo_subset_Icc_self hs))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact interior z h t μ hs

theorem cut_bound (z : Budget w D) (h : 2 ≤ β) (t μ : ℝ) (K : ℕ) :
    β * (vol X * squareAt w t β μ K - toll D t μ β) ≤ cut w t β μ K := by
  have p : 0 < β := by linarith
  have q := vol_pos X
  have j : IntegrableOn (strip w t β μ K) (Set.Ioo 0 1) :=
    (strip_cont _ _ _ _ _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have a : IntegrableOn (fun _ : ℝ => squareAt w t β μ K - toll D t μ β / vol X)
      (Set.Ioo 0 1) := integrableOn_const (by simp [Real.volume_Ioo])
  have i := setIntegral_mono_on a j measurableSet_Ioo fun _ hs =>
    strip_lower z h t μ K (Set.Ioo_subset_Icc_self hs)
  rw [setIntegral_const] at i
  simp only [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,
    ENNReal.toReal_one,one_smul] at i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left i (mul_pos p q).le)
  rw [mul_assoc,mul_sub (vol X),mul_div_cancel₀ _ q.ne']

theorem static_bound {ρ C S : ℝ} (z : Budget w D) (h : 2 ≤ β)
    (g : Gibbs w t β μ ρ C S) :
    β * (vol X * S - toll D t μ β) ≤ susceptibility w t β μ :=
  le_of_tendsto_of_tendsto' ((((square_limit g).const_mul (vol X)).sub_const _).const_mul _)
    (remove z (by linarith) t μ) (cut_bound z h t μ)

end Kubo
end HH
