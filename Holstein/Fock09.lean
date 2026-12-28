module

public import Holstein.Fock08

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- TraceMeans -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K L M : ℕ} {w : Edge X → ℝ} {D t μ β d E : ℝ}
    {U : Op (Basis X K)} {R : ∀ k, Op (Basis X k)}
    {ψ : Wave X} {φ : ℕ → ℕ}

variable {u : ℕ → Wave X} {a ρ : ℕ → ℝ}

variable {F : ∀ k, Basis X k → ℝ} {f : ℕ → ℝ} {C S : ℝ}

theorem Track.average (g : Track w t R φ u a ρ) (hw : Budget w D) (hb : 0 < β)
    (b : ∀ k, Box (F k))
    (v : ∀ i, Tendsto (fun n => F (φ n) (index w t (R (φ n)) i)) atTop (𝓝 (f i)))
    (p : Tendsto (fun k => Z (ham k w t μ) (R k) β) atTop (𝓝 (partition w t μ β)))
    (e : Tendsto (fun k => Heat.average (ham k w t μ) (R k) β (F k)) atTop (𝓝 C)) :
    HasSum (fun i => boltz a ρ (vol X) μ β i * f i) (partition w t μ β * C) := by
  obtain ⟨s,l⟩ := g.trace hw hb μ b v
  have y := (p.mul e).comp g.mono.tendsto_atTop
  have q : Tendsto (fun n => ∑ j, Heat.weight (ham (φ n) w t μ) (R (φ n)) β j * F (φ n) j)
      atTop (𝓝 (partition w t μ β * C)) := by
    refine y.congr fun n => ?_
    rw [Function.comp_apply,Heat.average,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Heat.prob,← mul_assoc,mul_div_cancel₀ _ (Z_pos ..).ne']
  rw [← tendsto_nhds_unique l q]
  exact s.hasSum

theorem Track.condition (g : Track w t R φ u a ρ) (hw : Budget w D) (hb : 0 < β)
    (b : ∀ k, Box (F k))
    (v : ∀ i, Tendsto (fun n => F (φ n) (index w t (R (φ n)) i)) atTop (𝓝 (f i)))
    (h : 0 < canonZ w t μ β d)
    (p : Tendsto (fun k => blockZ w t μ β (R k) d) atTop (𝓝 (canonZ w t μ β d)))
    (e : Tendsto (fun k => Fixed.conditioned w t μ β d (R k) (F k)) atTop (𝓝 C)) :
    HasSum (fun i => if ρ i = d then boltz a ρ (vol X) μ β i * f i else 0)
      (canonZ w t μ β d * C) := by
  obtain ⟨s,l⟩ := g.trace hw hb μ
    (F:=fun k j => if density j = d then F k j else 0)
    (f:=fun i => if ρ i = d then f i else 0)
    (fun k i => by dsimp only; split;exact b k i;norm_num) (fun i => by
      by_cases hi : ρ i = d
      · rw [ite_eq_left hi]
        refine (v i).congr' ?_
        filter_upwards [g.fixed i] with n hn
        rw [hn,ite_eq_left hi]
      rw [ite_eq_right hi]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [g.fixed i] with n hn
      rw [hn,ite_eq_right hi])
  simp only [mul_ite,mul_zero] at s l
  have q : Tendsto (fun n => ∑ j, if density j = d then
      Heat.weight (ham (φ n) w t μ) (R (φ n)) β j * F (φ n) j else 0)
      atTop (𝓝 (canonZ w t μ β d * C)) := by
    refine ((p.mul e).comp g.mono.tendsto_atTop).congr' ?_
    filter_upwards [g.mono.tendsto_atTop.eventually (p.eventually_ne h.ne')] with n hn
    rw [Function.comp_apply,Fixed.conditioned,mul_div_cancel₀ _ hn]
    simp only [ite_mul,zero_mul]
  rw [← tendsto_nhds_unique l q]
  exact s.hasSum
end Spectrum
end HH

/- SpectralLaw -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K L M : ℕ} {w : Edge X → ℝ} {D t μ β d E : ℝ}
    {U : Op (Basis X K)} {R : ∀ k, Op (Basis X k)}
    {ψ : Wave X} {φ : ℕ → ℕ}

variable {u : ℕ → Wave X} {a ρ : ℕ → ℝ}

variable {F : ∀ k, Basis X k → ℝ} {f : ℕ → ℝ} {C S : ℝ}

theorem Track.law (g : Track w t R φ u a ρ) (hw : Budget w D) : SpectralLaw w t u a ρ := by
  intro μ β hb
  have bc (k) : Box (fun s => CDW (R k s)) := by
    intro s
    have e := ((compatible_charge X).bnd k).expect (R k s)
    rw [mean_diag,(g.frame _).norm,mul_one] at e
    exact e
  have bs (k) : Box (fun s => SC (R k s)) := by
    intro s
    have e := ((compatible_pair X).bnd k).expect (R k s)
    rw [pair_ev,(g.frame _).norm,mul_one] at e
    exact e
  have vc (i) : Tendsto (fun n => CDW (mode w t (R (φ n)) i)) atTop (𝓝 (chargeOrder (u i))) := by
    have p := g.expect i (compatible_charge X).bnd (c:=chargeOrder (u i)) (by
      simp only [mean_diag];exact cdw_limit (g.full i))
    simp only [mean_diag] at p
    exact p
  have vs (i) : Tendsto (fun n => SC (mode w t (R (φ n)) i)) atTop (𝓝 (pairOrder (u i))) := by
    have p := g.expect i (compatible_pair X).bnd (c:=pairOrder (u i)) (by
      simp only [pair_ev];exact sc_limit (g.full i))
    simp only [pair_ev] at p
    exact p
  refine ⟨g.total hw hb μ,g.restricted hw hb μ,?_,?_⟩
  · intro d C S h
    obtain ⟨p,x,y,z⟩ := h.2 R g.frame
    exact ⟨g.average hw hb (fun _ => density_box) (fun i =>
      tendsto_const_nhds.congr' ((g.fixed i).mono fun _ e => e.symm)) p x,
      g.average hw hb bc vc p y,g.average hw hb bs vs p z⟩
  · intro d C S h
    obtain ⟨p,x,_,y⟩ := (h μ).2 R g.frame
    exact ⟨g.condition hw hb bc vc (h μ).1 p x,g.condition hw hb bs vs (h μ).1 p y⟩
end Spectrum
end HH

/- Lowest -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K L M : ℕ} {w : Edge X → ℝ} {D t μ β d E : ℝ}
    {U : Op (Basis X K)} {R : ∀ k, Op (Basis X k)}
    {ψ : Wave X} {φ : ℕ → ℕ}

variable {u : ℕ → Wave X} {a ρ : ℕ → ℝ}

omit [Nonempty X] in
theorem first_lower {i : ℕ} (h : Frame w t U)
    (k : ∀ j < i, density (index w t U j) ≠ d)
    {v : Vec (Basis X K)} (p : mass v = 1) (s : Sector v d) :
    level w t U i ≤ ev v (ham K w t 0) := by
  have x (j) (q : U j ⬝ᵥ v ≠ 0) : density j = d := by
    by_contra e
    apply q
    refine sum_eq_zero fun l _ => ?_
    by_cases a : U j l = 0
    · rw [a,zero_mul]
    by_cases b : v l = 0
    · rw [b,mul_zero]
    exact (e ((h.2 j l a).symm.trans (s l b))).elim
  rw [← mul_one (level _ _ _ _),← p,← h.1.1.parseval,Finset.mul_sum,← h.1.expect (ham_sym ..)]
  refine sum_le_sum fun j _ => ?_
  by_cases y : U j ⬝ᵥ v = 0
  · simp [y]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  let a := fun l => ev (U l) (ham K w t 0)
  let b := (sorted a).choose.symm j
  have e : slot a b.val = j := (slot_val a b).trans ((sorted a).choose.apply_symm_apply j)
  have c : i ≤ b.val := by
    by_contra! l
    exact k _ l ((congrArg density e).trans (x _ y))
  exact (slot_le a c b.isLt).trans_eq (congrArg a e)

theorem Track.lowest (g : Track w t R φ u a ρ) (hw : Budget w D)
    (hd : d ∈ charges X) : ∃ i, ρ i = d ∧ Fixed.Canonical w t d (u i) := by
  have j : ∃ i, ρ i = d := by
    by_contra! l
    have e := g.restricted hw zero_lt_one 0 d
    simp only [ite_eq_right (l _)] at e
    exact (canonZ_pos hw t 0 le_rfl hd).ne (hasSum_zero.unique e)
  let i := Nat.find j
  have b : ρ i = d := Nat.find_spec j
  refine ⟨i,b,Fixed.canonical_of_lower (g.full i) (b ▸ g.charge i)
    (energy_of_residue (g.full i) (g.residue hw i 0)) ?_⟩
  intro K v p s
  have h : ∀ᶠ n in atTop, ∀ m ∈ range i, density (index w t (R (φ n)) m) ≠ d := by
    rw [Finset.eventually_all]
    intro m hm
    filter_upwards [g.fixed m] with n hn
    rw [hn]
    exact Nat.find_min j (mem_range.mp hm)
  rw [zero_mul,sub_zero]
  apply le_of_tendsto (g.levels i)
  filter_upwards [h,g.mono.tendsto_atTop.eventually (eventually_ge_atTop K)] with n hn y
  exact (first_lower (g.frame _) (i:=i) (fun m l => hn m (mem_range.mpr l))
    ((spread_mass (grow_inj y) v).trans p) (Fixed.sector_pad y s)).trans_eq
      (spread_ev (grow_inj y) (same_ham y w t 0) _)
theorem Track.minimum (g : Track w t R φ u a ρ) (hw : Budget w D) (μ d : ℝ) :
    (∃ ψ, Ground w t μ ψ d) ↔ ∃ i, ρ i = d ∧ a i-μ*(vol X*ρ i) = groundE w t μ := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨K,j,x⟩ := h.1.nonzero
    have y := charge_mem j
    rw [h.2.1 K j x] at y
    obtain ⟨i,hi,q⟩ := g.lowest hw y
    obtain ⟨E,e,l⟩ := q.2.2 μ
    refine ⟨i,hi,?_⟩
    rw [tendsto_nhds_unique (energy_of_residue (g.full i) (g.residue hw i μ)) e]
    refine le_antisymm (ge_of_tendsto (cut_energy h.1 h.2.2) ?_) (full_lower hw q.1 e)
    filter_upwards [cut_mass h.1] with n hn
    exact l _ _ hn (cut_sector h.2.1 _)
  rintro ⟨i,rfl,e⟩
  refine ⟨u i,g.full i,g.charge i,?_⟩
  rw [← e]
  exact energy_of_residue (g.full i) (g.residue hw i μ)

end Spectrum
end HH

/- Scaled -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

def costUnit (D t μ : ℝ) := 8*D*|t|+|μ|

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}
variable {γ : ℝ}

end Heat
end HH

/- Susceptibility -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

theorem canon_deriv (hw : Budget w D) (hβ : 1 ≤ β) (t μ q : ℝ) :
    HasDerivAt (fun x => canonZ w t x β q) (β*vol X*(canonZ w t μ β q * q)) μ := by
  have j : (fun x => canonZ w t x β q) =
      fun x => canonZ w t μ β q * exp (β*vol X*(x-μ)*q) :=
    funext fun _ => canon_tilt hw hβ t μ _ q
  rw [j]
  have h := (((((hasDerivAt_id' μ).sub_const μ).const_mul (β*vol X)).mul_const q).exp).const_mul
    (canonZ w t μ β q)
  simp only [sub_self,mul_zero,zero_mul,exp_zero,one_mul,mul_one] at h
  convert h using 1
  ring

theorem partition_deriv (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    HasDerivAt (fun x => partition w t x β)
      (β*vol X*(∑ q ∈ charges X, canonZ w t μ β q * q)) μ := by
  simp only [← canon_sum hw t _ hβ,Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => canon_deriv hw hβ t μ i

theorem free_deriv (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    HasDerivAt (free w t β) (meanCharge w t β μ) μ := by
  have b := partition_pos hw t μ hβ
  have v := mul_pos (show 0 < β by linarith) (vol_pos X)
  convert ((partition_deriv hw hβ t μ).log b.ne').div_const (β*vol X) using 1
  · rfl
  unfold meanCharge moment
  simp only [id_eq]
  rw [div_right_comm,mul_div_cancel_left₀ _ v.ne']

theorem fluctuation_eq (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    fluctuation w t β μ =
      moment w t β μ (fun q => q^2) - (meanCharge w t β μ)^2 := by
  let d := meanCharge w t β μ
  have j : (∑ q ∈ charges X, canonZ w t μ β q * q) = d * partition w t μ β :=
    (div_mul_cancel₀ _ (partition_pos hw t μ hβ).ne').symm
  change (∑ q ∈ charges X, canonZ w t μ β q * (q-d)^2) / partition w t μ β = _ - d^2
  have e (q : ℝ) : canonZ w t μ β q * (q-d)^2 = canonZ w t μ β q * q^2 -
      canonZ w t μ β q * q * (2*d) + canonZ w t μ β q * d^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,j,canon_sum hw t μ hβ,moment]
  have l := partition_pos hw t μ hβ
  field_simp
  ring

theorem density_deriv (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    HasDerivAt (meanCharge w t β) (β*vol X*fluctuation w t β μ) μ := by
  have h : HasDerivAt (fun x => ∑ q ∈ charges X, canonZ w t x β q * q)
      (β*vol X*(∑ q ∈ charges X, canonZ w t μ β q * q^2)) μ := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    convert (canon_deriv hw hβ t μ i).mul_const i using 1
    ring
  have l := partition_pos hw t μ hβ
  rw [fluctuation_eq hw hβ]
  convert h.div (partition_deriv hw hβ t μ) l.ne' using 1
  · rfl
  simp only [meanCharge,moment,id_eq]
  field_simp

theorem variance_range (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    fluctuation w t β μ ∈ Set.Ioc (0:ℝ) 1 := by
  have p := partition_pos hw t μ hβ
  constructor
  · have e : ∃ q ∈ charges X, q ≠ meanCharge w t β μ := by
      by_cases h : -1 = meanCharge w t β μ
      · exact ⟨1,(ends X).2,by linarith⟩
      · exact ⟨-1,(ends X).1,h⟩
    obtain ⟨i,r,j⟩ := e
    exact div_pos (sum_pos' (fun q h => mul_nonneg (canonZ_pos hw _ _ hβ h).le (sq_nonneg _))
      ⟨i,r,mul_pos (canonZ_pos hw _ _ hβ r) (sq_pos_of_ne_zero (sub_ne_zero.mpr j))⟩) p
  · rw [fluctuation_eq hw hβ]
    have c := moment_le (f:=fun q => q^2) (g:=fun _ => 1) hw hβ t μ
      (fun q h => by simpa using pow_le_pow_left₀ (abs_nonneg _) (charge_bound h) 2)
    have o : moment w t β μ (fun _ => 1) = 1 := by
      simp only [moment,mul_one,canon_sum hw t μ hβ,div_self p.ne']
    exact (sub_le_self _ (sq_nonneg _)).trans (c.trans_eq o)

theorem density_strict (hw : Budget w D) (hβ : 1 ≤ β) (t : ℝ) :
    StrictMono (meanCharge w t β) := by
  apply strictMono_of_deriv_pos
  intro μ
  rw [(density_deriv hw hβ t μ).deriv]
  exact mul_pos (mul_pos (by linarith) (vol_pos X)) (variance_range hw hβ t μ).1

end Heat
end HH

/- Rounding -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

theorem finite_thermodynamics : FiniteThermodynamics := by
  intro X _ _ _ w D t β hw hβ
  refine ⟨density_strict hw hβ t,fun μ => ⟨?_,canon_sum hw t μ hβ,
    fun R a f => moment_limit hw hβ a μ f,fun _ _ _ g => (meanCharge_eq hw hβ g).symm,
    free_deriv hw hβ t μ,density_deriv hw hβ t μ,variance_range hw hβ t μ⟩⟩
  intro q h
  exact ⟨canonZ_pos hw t μ hβ h,by simpa only [sub_zero] using canon_tilt hw hβ t 0 μ q⟩

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

variable {H κ ε x C S : ℝ}

end Heat
end HH

/- Cooling -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

theorem thermal_tail (hw : Budget w D) (t μ : ℝ) (h : 1 ≤ β) :
    partition w t μ β ≤ exp (-(β-1)*groundE w t μ) * partition w t μ 1 := by
  choose R a using fun i => exists_frame i w t
  apply le_of_tendsto_of_tendsto (partition_limit hw h a μ)
    ((partition_limit hw le_rfl a μ).const_mul _)
  refine Eventually.of_forall fun k => ?_
  change Z (ham k w t μ) (R k) β ≤ exp (-(β-1)*groundE w t μ) * Z (ham k w t μ) (R k) 1
  rw [Z,Z,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have g := ray_lower hw t μ (R k i)
  rw [(a k).norm i,mul_one] at g
  rw [weight,weight,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h)]

theorem free_to_ground (hw : Budget w D) (t μ : ℝ) (h : 1 ≤ β) :
    0 ≤ free w t β μ - pressure w t μ ∧
    free w t β μ - pressure w t μ ≤ (2*costUnit D t μ + 8)/β := by
  have hb : 0 < β := by linarith
  have hp := mul_pos hb (vol_pos X)
  have e : free w t β μ * (β*vol X) = log (partition w t μ β) :=
    div_mul_cancel₀ _ hp.ne'
  have m : pressure w t μ * (β*vol X) = -β * groundE w t μ := by
    rw [mul_left_comm,pressure_eq];ring
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [zero_mul,sub_mul,e,m,sub_nonneg,← exp_le_exp,exp_log (partition_pos hw t μ h)]
    exact partition_lower hw h t μ
  · have g := (thermal_tail hw t μ h).trans
      (mul_le_mul_of_nonneg_left (partition_upper hw le_rfl t μ) (exp_pos _).le)
    have k := log_le_log (partition_pos hw t μ h) g
    rw [← exp_add,log_exp,one_mul] at k
    have a := (abs_le.mp (groundE_range hw t μ)).2
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul,e,m,← mul_assoc,div_mul_cancel₀ _ hb.ne',costUnit]
    unfold allowance at k a
    linarith only [k,a]

variable {Y : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (Y n)]
    {W : ∀ n, Edge (Y n) → ℝ} {D t H κ ε β c l r : ℝ}
    {F : ℝ → ℝ} {d C S : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
end Heat
end HH

/- ThermalValidity -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

theorem thermal_validity : ThermalValidity := by
  intro X _ _ _ w D t β μ hw h
  obtain ⟨d,C,S,g⟩ := gibbs hw h t μ
  refine ⟨?_,free_to_ground hw t μ h,d,C,S,g,fun _ _ _ p => g.unique p,
    fun _ r => g.bare hw h r,?_⟩
  · intro K
    obtain ⟨U,a⟩ := exists_frame K w t
    exact ⟨U,a,a.eigen⟩
  intro b
  choose M e using hot_limit hw t μ h b
  choose R a using fun i => exists_frame i w t
  refine ⟨of M,limit_order (F:=fun k => hotCorrelation w t β μ (R k) b)
    (fun k => hot_valid (a k) β μ b) (fun x y => e x y R a) ?_,fun U f x y => e x y U f⟩
  simp only [hot_grand]
  cases b
  · exact (g.2 R a).2.2.1
  · exact (g.2 R a).2.2.2

end Heat
end HH

/- TraceMatrix -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K L M : ℕ} {w : Edge X → ℝ} {D t μ β d E : ℝ}
    {U : Op (Basis X K)} {R : ∀ k, Op (Basis X k)}
    {ψ : Wave X} {φ : ℕ → ℕ}

variable {u : ℕ → Wave X} {a ρ : ℕ → ℝ}

theorem Track.matrices (g : Track w t R φ u a ρ) (hw : Budget w D) :
    TraceMatrix w t u a ρ := by
  intro b
  choose F h using fun i => wave_order X (u i) (g.full i) b
  refine ⟨F,h,?_⟩
  intro μ β hb
  have l (x y : Site X) (i : ℕ) :
      Tendsto (fun k => correlation b (mode w t (R (φ k)) i) x y) atTop (𝓝 (F i x y)) := by
    let A := fun k => (probe b x k)ᵀ * probe b y k
    have p (k) : Bnd (A k) 1 := by
      simpa only [mul_one] using (((probe_ok b x).bnd k).T.mul ((probe_ok b y).bnd k))
    have e := g.expect i p (c:=F i x y) (by
      simp only [A,ev_mul,transpose_transpose]
      exact (h i).2 x y)
    simp only [A,ev_mul,transpose_transpose] at e
    exact e
  have k (x y : Site X) (n : ℕ) : Box (fun i => correlation b (R n i) x y) :=
    fun i => correlation_bound b _ ((g.frame n).norm i).le x y
  have r := lt_of_lt_of_le zero_lt_one hb
  constructor
  · intro d C S v
    obtain ⟨_,_,d',C',S',j,_,_,e⟩ := thermal_validity X w D t β μ hw hb
    obtain ⟨rfl,rfl,rfl⟩ := v.unique j
    obtain ⟨M,p,y⟩ := e b
    refine ⟨M,p,?_,y⟩
    intro x z
    exact g.average hw r (k x z) (l x z) (v.2 R g.frame).1 (y R g.frame x z)
  intro d hd C S v
  obtain ⟨M,p,y⟩ := Fixed.matrix_order hw μ hb hd v b
  refine ⟨M,p,?_,y⟩
  intro x z
  exact g.condition hw r (k x z) (l x z) (v μ).1 ((v μ).2 R g.frame).1 (y R g.frame x z)
end Spectrum
end HH

/- CompleteGibbs -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

theorem complete_gibbs : CompleteGibbs := by
  intro X _ _ _ w t D hw
  obtain ⟨R,φ,u,a,ρ,h⟩ := extract_track hw t
  refine ⟨u,a,ρ,h.sorted,h.diverges hw,fun i =>
    ⟨h.full i,h.domain hw i,h.charge i,h.residue hw i⟩,
    h.ortho,fun _ => h.complete hw,fun _ => h.lowest hw,h.minimum hw,?_,h.law hw,h.matrices hw⟩
  intro d hd β hb
  obtain ⟨C,S,p⟩ := Fixed.canonical_gibbs hw hb hd t
  exact ⟨C,S,p,fun _ _ => p.unique⟩

end Spectrum
end HH

/- Fibre -/
open Finset Filter Topology
namespace HH

open Matrix

def fibre {K : ℕ} (x y : Ion K) := ∑' n, numberWave x n * numberWave y n

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} {s t : Basis X K} {e : Edge X}

theorem fibre_matched {x y : Ion K} (q : x.1 = y.1) :
    fibre x y = if x = y then 1 else 0 := by
  rcases x with ⟨⟨p,u⟩,j⟩
  rcases y with ⟨b,k⟩
  change (p,u) = b at q; subst b
  cases p
  · simpa [fibre,numberWave,Fin.val_inj] using (shift_orth u j.val k.val).tsum_eq
  · simp [fibre,numberWave,Fin.val_inj,eq_comm]

@[simp] theorem fibre_self (x : Ion K) : fibre x x = 1 := by simp [fibre_matched (x:=x) rfl]

omit [DecidableEq X] in
theorem fibre_agree (v : ∏ i, fibre (s i) (t i) ≠ 0) (i : Site X)
    (h : labels s i = labels t i) : s i = t i := by
  by_contra k
  exact v (prod_eq_zero (mem_univ i) ((fibre_matched h).trans (ite_eq_right k)))

omit [DecidableEq X] in
theorem dressed_support {A : Op (Conf X Label)} (h : dressed K A s t ≠ 0) :
    A (labels s) (labels t) ≠ 0 ∧ ∀ i, labels s i = labels t i → s i = t i := by
  change A (labels s) (labels t) * ∏ i, fibre (s i) (t i) ≠ 0 at h
  exact ⟨left_ne_zero_of_mul h,fibre_agree (right_ne_zero_of_mul h)⟩

omit [Fintype X] in
theorem same_off_site {U : Type} (s t : Conf X U) (x : Site X) :
    Function.update s x (t x) = t ↔ ∀ z, z ≠ x → s z = t z := by
  constructor
  · exact fun h z n => by simpa only [Function.update_of_ne n] using congrFun h z
  · intro h
    funext z
    by_cases v : z = x
    · simp [v]
    rw [Function.update_of_ne v,h z v]

omit [Fintype X] in
theorem same_off_bond {U : Type} (s t : Conf X U) (e : Edge X) :
    put e s (view e t) = t ↔ ∀ z, Off z e → s z = t z := by
  constructor
  · exact fun h z n => (put_off n s (view e t)).symm.trans (congrFun h z)
  · intro h
    funext z
    by_cases v : z = left e
    · simp [v,view]
    by_cases w : z = right e
    · simp [w,view]
    exact (put_off ⟨v,w⟩ s (view e t)).trans (h z ⟨v,w⟩)

theorem dressed_loc (K : ℕ) (x : Site X) (A : Op Label) :
    dressed K (loc x A) = loc x (electronOp K A) := by
  ext s t
  by_cases h : Function.update s x (t x) = t
  · have a := (same_off_site ..).mp h
    have b : Function.update (labels s) x (labels t x) = labels t :=
      (same_off_site ..).mpr fun z n => congrArg Prod.fst (a z n)
    have g : ∏ i, fibre (s i) (t i) = fibre (s x) (t x) :=
      prod_eq_single x (fun z _ n => by rw [a z n,fibre_self])
        (fun q => (q (mem_univ _)).elim)
    change loc x A (labels s) (labels t) * ∏ i, fibre (s i) (t i) = _
    rw [g]
    simp only [loc,embed,of_apply,ite_eq_left h,ite_eq_left b];rfl
  · have z : dressed K (loc x A) s t = 0 := by
      by_contra k
      obtain ⟨a,b⟩ := dressed_support k
      exact h ((same_off_site ..).mpr fun i n => b i ((local_support a).1 i n))
    rw [z];simp [loc,embed,h]

theorem dressed_pair (K : ℕ) (x : Site X) :
    dressed K (fermion x true * fermion x false) = loc x (pairOp K) := by
  rw [fermion,fermion,signed_local _ _ (annihilator_odd false), dressed_loc, electron_pair]

end HH

/- Dress -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} {s t : Basis X K} {e : Edge X}

theorem fibre_bond (h : put e s (view e t) = t) :
    ∏ i, fibre (s i) (t i) =
      fibre (s (left e)) (t (left e)) * fibre (s (right e)) (t (right e)) := by
  rw [← Fintype.prod_ite_eq (left e) (fun z => fibre (s z) (t z)) (M:=ℝ),
      ← Fintype.prod_ite_eq (right e) (fun z => fibre (s z) (t z)) (M:=ℝ),
      ← prod_mul_distrib]
  refine prod_congr rfl fun z _ => ?_
  by_cases l : z = left e
  · simp [l]
  by_cases r : z = right e
  · simp [r]
  simp [Ne.symm l,Ne.symm r,(same_off_bond ..).mp h z ⟨l,r⟩]

theorem dressed_bond (K : ℕ) (e : Edge X) (A B : Op Label) :
    dressed K (bond e (tensor A B)) = bond e (tensor (electronOp K A) (electronOp K B)) := by
  ext s t
  by_cases h : put e s (view e t) = t
  · have a := (same_off_bond ..).mp h
    have b : put e (labels s) (view e (labels t)) = labels t :=
      (same_off_bond ..).mpr fun z n => congrArg Prod.fst (a z n)
    change bond e (tensor A B) (labels s) (labels t) * ∏ i, fibre (s i) (t i) = _
    rw [fibre_bond h]
    simp only [bond,embed,of_apply,ite_eq_left h,ite_eq_left b,tensor]
    rw [mul_mul_mul_comm];rfl
  · have z : dressed K (bond e (tensor A B)) s t = 0 := by
      by_contra k
      obtain ⟨a,b⟩ := dressed_support k
      simp only [bond,embed,of_apply] at a
      split at a
      next q => exact h ((same_off_bond ..).mpr fun i n => b i ((same_off_bond ..).mp q i n))
      exact a rfl
    rw [z];simp [bond,embed,h]

theorem fibre_symmetric (x y : Ion K) : fibre x y = fibre y x := by simp only [fibre,mul_comm]

theorem dress_parity (K : ℕ) (u : Bool) :
    electronOp K ((annihilator u)ᵀ * diagonal fun x => sign x.1) =
      (electronOp K (annihilator u))ᵀ * diagonal (fun x => sign x.1.1) := by
  ext x y
  simp only [electronOp,of_apply,mul_diagonal,transpose_apply]
  rw [mul_right_comm]
  change _ * fibre x y * _ = _ * fibre y x * _
  rw [fibre_symmetric]

theorem dressed_direction (K : ℕ) (e : Edge X) (u : Bool) :
    dressed K ((fermion (left e) u)ᵀ * fermion (right e) u) = JW e (directed K u) := by
  have a : dressed K (bond e (rawHop u)) = bond e (directed K u) := by
    rw [rawHop,dressed_bond,dress_parity];rfl
  rw [bare_bond,JW,string_comm,← a]
  ext s t
  simp only [dressed,of_apply,mul_diagonal,middle_string]
  rw [mul_right_comm]

end HH

/- Electrons -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}

omit [DecidableEq X] in
theorem dressed_T (K : ℕ) (A : Op (Conf X Label)) : dressed K Aᵀ = (dressed K A)ᵀ := by
  ext s t
  change A (labels t) (labels s) * ∏ i, fibre (s i) (t i) =
      A (labels t) (labels s) * ∏ i, fibre (t i) (s i)
  congr 1
  exact prod_congr rfl fun _ _ => fibre_symmetric ..

omit [DecidableEq X] in
theorem dressed_add (K : ℕ) (A B : Op (Conf X Label)) :
    dressed K (A+B) = dressed K A + dressed K B := by
  ext s t; simp [dressed,add_mul]

theorem dressed_spin_sum (K : ℕ) (e : Edge X) :
    dressed K (∑ u : Bool, ((fermion (left e) u)ᵀ * fermion (right e) u +
      (fermion (right e) u)ᵀ * fermion (left e) u)) = JW e (hop K) := by
  have aux (u : Bool) : dressed K ((fermion (right e) u)ᵀ * fermion (left e) u) =
      JW e (directed K u)ᵀ := by
    rw [← JW_T,← dressed_direction,← dressed_T,transpose_mul,transpose_transpose]
  rw [hopping]
  simp only [Fintype.sum_bool,dressed_add,dressed_direction,aux,JW,bond_add,mul_add]

theorem dressed_transfer (K : ℕ) (w : Edge X → ℝ) :
    dressed K (transfer w) = kinetic K w := by
  unfold kinetic
  simp only [← dressed_spin_sum]
  ext s t
  simp only [transfer,dressed,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul,mul_assoc]

theorem excess_entry (s t : Conf X Label) :
    excess X s t = if s = t then ∑ x, (occupation false (s x) + occupation true (s x) - 1)
      else 0 := by
  by_cases h : s = t <;> simp [excess,lattice_number,Matrix.sum_apply,h]

theorem dressed_excess (K : ℕ) (X : Type) [Fintype X] [DecidableEq X] :
    dressed K (excess X) = diagonal total := by
  ext s t
  by_cases a : s = t
  · subst t
    change excess X (labels s) (labels s) * ∏ i, fibre (s i) (s i) = _
    simp [excess_entry,total,particle_charge,labels]
  rw [diagonal_apply_ne _ a]
  by_contra h
  obtain ⟨b,c⟩ := dressed_support h
  rw [excess_entry] at b
  split at b
  next d => exact a (funext fun i => c i (congrFun d i))
  exact b rfl

theorem lattice_proof : LatticeCAR := by
  intro X _ _
  refine ⟨fun x y u v => ⟨lattice_anti x y u v,lattice_car x y u v⟩,
    fun x K => dressed_pair K x,fun K => dressed_excess K X,?_⟩
  intro w K t μ
  rw [ham,dressed_transfer,dressed_excess]

end HH

/- Radius -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {w : Edge X → ℝ} {B a s : ℝ}

theorem adjacent_bound (l : ∀ i, (#{j | 0 < w (i,j)} : ℝ) ≤ B)
    (r : ∀ j, (#{i | 0 < w (i,j)} : ℝ) ≤ B) (x : Site X) :
    (#(adjacent w x) : ℝ) ≤ 1+B := by
  rw [adjacent,add_comm]
  refine le_trans (Nat.cast_le.mpr (card_insert_le ..)) ?_
  rw [Nat.cast_add,Nat.cast_one]
  refine add_le_add_left ?_ _
  split
  · exact (Nat.cast_le.mpr card_image_le).trans (r _)
  · exact (Nat.cast_le.mpr card_image_le).trans (l _)

theorem ball_bound (hb : 0 ≤ B) (q : ∀ x, (#(adjacent w x) : ℝ) ≤ B) (x : Site X)
    (r : ℕ) : (#(ball w x r) : ℝ) ≤ B^r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball,pow_succ]
    refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun i _ => q i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ih hb

theorem count_above (S : Finset (Site X)) (f : Site X → ℝ) (h : ∀ y, |f y| ≤ 1)
    (hs : 0 < s) :
    ∑ y, f y ≤ size (Site X)*(s/2) + (#S:ℝ) + (#{y | y ∉ S ∧ s/2 ≤ f y}:ℝ) := by
  have a (y : Site X) : f y ≤ s/2 + (if y ∈ S then 1 else 0) +
      (if y ∉ S ∧ s/2 ≤ f y then 1 else 0) := by
    have e := (abs_le.mp (h y)).2
    by_cases g : y ∈ S
    · simp only [g,ite_true,not_true_eq_false,false_and,ite_false];linarith
    simp only [g,ite_false,not_false_eq_true,true_and];split <;> linarith
  refine (sum_le_sum (fun i _ => a i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const_univ]
  simp

end HH

/- FarOrder -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {w : Edge X → ℝ} {B a s : ℝ}

theorem separated_pairs [Nonempty X] (hb : 0 ≤ B)
    (q : ∀ x, (#(adjacent w x) : ℝ) ≤ B) (r : ℕ) {M : Op (Site X)}
    (h : OrderMatrix a M) (hs : 0 < s) (lo : s ≤ a) (c : 4*B^r ≤ s*vol X) :
    s/4 * vol X ^ 2 ≤ farCount w M r s := by
  have g (x : Site X) : ∑ y, M x y ≤ size (Site X)*(s/2) + B^r +
      (#{y | y ∉ ball w x r ∧ s/2 ≤ M x y}:ℝ) :=
    (count_above (ball w x r) (M x) (h.2.1 x) hs).trans
      (add_le_add_left (add_le_add_right (ball_bound hb q x r) _) _)
  have k : ev (fun _ => 1) M ≤ size (Site X) * (size (Site X)*(s/2) + B^r) +
      farCount w M r s := by
    simpa only [ev,mulVec,dotProduct,one_mul,mul_one,farCount,
      sum_add_distrib,sum_const_univ,mul_add] using sum_le_sum (s:=univ) (fun x _ => g x)
  rw [uniform_ev,show grand M = a from h.2.2.2.1,show size (Site X) = vol X from size_sites X] at k
  linarith only [k,mul_le_mul_of_nonneg_left lo (sq_nonneg (vol X)),
    mul_le_mul_of_nonneg_left c (vol_pos X).le]

theorem far_order : FarOrder := by
  intro X _ _ _ w B hb l u a M h r s hs lo c
  exact separated_pairs (B:=1+B) (by positivity) (adjacent_bound l u) r h hs lo c

end HH
