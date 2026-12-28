module

public import Holstein.Fock03

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- Attainment -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}
    {v : ∀ n, Vec (Basis X n)} {φ : ℕ → ℕ}

theorem Full.mass_le (h : Full ψ) (K : ℕ) : mass (part K ψ) ≤ 1 := by
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop K] with L he
  rw [← part_grow he]
  exact restrict_mass (grow_inj he) _

theorem Full.nonzero (h : Full ψ) : ∃ K, ∃ s, part K ψ s ≠ 0 := by
  obtain ⟨K,hK⟩ := (Tendsto.eventually_ne h (by norm_num : (1:ℝ) ≠ 0)).exists
  refine ⟨K,?_⟩
  by_contra! e
  apply hK; simp [mass,e]

theorem limit_energy (hw : Budget w D) (hu : ∀ K, mass (v K) = 1)
    (he : ∀ K, ev (v K) (ham K w t μ) = bottom (ham K w t μ))
    (hf : StrictMono φ) (hv : Tendsto (fun n => extendWave (v (φ n))) atTop (𝓝 ψ)) :
    Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 (groundE w t μ)) := by
  have a := limit_full hw hu he hf hv
  let C := 2*allowance X D t μ
  have h (K : ℕ) : ev (part K ψ) (ham K w t μ) ≤
      groundE w t μ + C * Real.sqrt (C/((K:ℝ)+1)) := by
    have k := (bottom_limit hw t μ).comp hf.tendsto_atTop
    apply le_of_tendsto_of_tendsto (ev_limit (partial_limit hv K) (ham K w t μ))
      (k.add_const _)
    filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop K)] with n hn
    rw [partial_extend hn]
    exact smaller_energy hw hn (hu _) (he _)
  have x := Tendsto.const_mul (groundE w t μ) a
  have y := ((div_succ_limit C).sqrt.const_mul C).const_add (groundE w t μ)
  rw [mul_one] at x
  rw [Real.sqrt_zero,mul_zero,add_zero] at y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le x y (fun i => ray_lower hw t μ _) h

theorem limit_sector {d : ℕ → ℝ} {P : ℝ → Prop}
    (hu : ∀ K, Sector (v K) (d K)) (hp : ∀ K, P (d K))
    (hf : StrictMono φ) (hv : Tendsto (fun n => extendWave (v (φ n))) atTop (𝓝 ψ))
    (a : Full ψ) : ∃ r, P r ∧ InSector ψ r := by
  have h (K : ℕ) (s : Basis X K) (hs : part K ψ s ≠ 0) :
      ∀ᶠ n in atTop, d (φ n) = density s := by
    filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop K),
      (tendsto_pi_nhds.mp (partial_limit hv K) s).eventually_ne hs] with n hn e
    rw [partial_extend hn,Function.comp_apply] at e
    exact (hu _ _ e).symm
  obtain ⟨K,i,hi⟩ := a.nonzero
  have b := h K i hi
  obtain ⟨n,hn⟩ := b.exists
  refine ⟨density i,hn ▸ hp _,?_⟩
  intro L j hj
  obtain ⟨r,hr,hs⟩ := ((h L j hj).and b).exists
  exact hr.symm.trans hs

theorem ground_from_minima (hw : Budget w D) {P : ℝ → Prop}
    (h : ∀ K, ∃ (u : Vec (Basis X K)) (d : ℝ), P d ∧ mass u = 1 ∧ Sector u d ∧
      ev u (ham K w t μ) = bottom (ham K w t μ)) :
    ∃ (ψ : Wave X) (d : ℝ), P d ∧ Ground w t μ ψ d := by
  choose v d hp hu hs he using h
  obtain ⟨ψ,φ,hf,hv⟩ := extract_wave hu
  have g := limit_full hw hu he hf hv
  obtain ⟨r,b,c⟩ := limit_sector hs hp hf hv g
  exact ⟨ψ,r,b,g,c,limit_energy hw hu he hf hv⟩

theorem full_lower (hw : Budget w D) (h : Full ψ) {E : ℝ}
    (he : Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 E)) :
    groundE w t μ ≤ E := by
  have g := Tendsto.const_mul (groundE w t μ) h
  rw [mul_one] at g
  exact le_of_tendsto_of_tendsto g he (Eventually.of_forall fun _ => ray_lower hw t μ _)

variable [Nonempty X]

theorem full_minimum (hw : Budget w D) (t μ : ℝ) : ∃ ψ d, Ground w t μ ψ d := by
  have h (K : ℕ) : ∃ (u : Vec (Basis X K)) (d : ℝ), True ∧ mass u = 1 ∧ Sector u d ∧
      ev u (ham K w t μ) = bottom (ham K w t μ) := by
    obtain ⟨v,d,h⟩ := sector_min K w t μ
    exact ⟨v,d,trivial,h⟩
  obtain ⟨ψ,d,_,g⟩ := ground_from_minima hw (P:=fun _ => True) h
  exact ⟨ψ,d,g⟩

end HH

/- Hopping -/
open Finset Filter Topology
namespace HH

open Matrix

theorem direction (K : ℕ) (u : Bool) :
    (electronOp K (annihilator u))ᵀ * diagonal (fun x => sign x.1.1) =
      Mirror.creation K u := by
  rw [electron_single,transpose_add,transpose_smul,transpose_transpose]
  ext x y
  simp only [mul_diagonal,Mirror.creation,ionize,tensor,unitM,of_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply]
  by_cases e : y.1.1 = true
  · have h : y.1 ≠ (false,false) := fun g => by simp [g] at e
    simp [h,e,sign]
  · have h : y.1 ≠ (true,!u) := fun g => by simp [g] at e
    simp [h,e,sign]

theorem hopping (K : ℕ) :
    hop K = ∑ u : Bool, (directed K u + (directed K u)ᵀ) := by
  simp only [directed,direction]
  simp only [electron_single]
  ext x y
  simp only [hop,channel,Mirror.creation,Fintype.sum_bool,tensor,of_apply,transpose_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sign,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,↓reduceIte]
  ring

end HH

/- Observables -/
open Finset Filter Topology
namespace HH

open Matrix

theorem almost_mono_limit {f r : ℕ → ℝ} (hf : ∀ i, f i ≤ 1) (hr : Tendsto r atTop (𝓝 0))
    (hr' : ∀ i, 0 ≤ r i) (h : ∀ i j, i ≤ j → f i ≤ f j + r i) :
    ∃ a : ℝ, Tendsto f atTop (𝓝 a) := by
  let g := fun i => f i - r i
  have b : BddAbove (Set.range g) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (sub_le_self _ (hr' i)).trans (hf i)
  let a := ⨆ i, g i
  refine ⟨a,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro y hy
    obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup hy
    filter_upwards [eventually_ge_atTop i] with j hj
    exact hi.trans_le (sub_le_iff_le_add.mpr (h _ _ hj))
  · intro y hy
    have v := hr.const_add a
    rw [add_zero] at v
    filter_upwards [v.eventually (gt_mem_nhds hy)] with i hi
    exact (sub_le_iff_le_add.mp (le_ciSup b i)).trans_lt hi

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}

def annihilate (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) : Op (Basis X K) :=
  (size (Site X))⁻¹ • ∑ x, loc x (pairOp K)

theorem SC_mass (u : Vec (Basis X K)) : SC u = mass (annihilate X K *ᵥ u) := by
  rw [SC,annihilate,smul_mulVec,sum_mulVec]
  congr 1
  funext s
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,avg,div_eq_inv_mul]

theorem same_annihilate (h : K ≤ L) (s t : Basis X K) :
    annihilate X L (grow h s) (grow h t) = annihilate X K s t := by
  simp only [annihilate,Matrix.sum_apply,Matrix.smul_apply,same_pair]

variable [Nonempty X]

theorem annihilate_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (K : ℕ) :
    Bnd (annihilate X K) 1 := by
  refine ((Bnd.sum (s:=univ) (fun x _ => (pair_bound K).loc' (I:=X) x)).smul _).mono ?_
  rw [abs_of_pos (inv_pos.mpr (size_pos _)),sum_const_univ,mul_one,inv_mul_cancel₀ (size_pos _).ne']

theorem ann_mono (p : Full ψ) (h : K ≤ L) :
    len (annihilate X K *ᵥ part K ψ) ≤ len (annihilate X L *ᵥ part L ψ) +
      Real.sqrt (1-mass (part K ψ)) := by
  let u := part L ψ
  let v := spread (grow h) (u ∘ grow h)
  let A := annihilate X L
  have e : (A *ᵥ v) ∘ grow h = annihilate X K *ᵥ part K ψ :=
    spread_mul (grow_inj h) (same_annihilate h) _
  rw [← e]
  refine (Real.sqrt_le_sqrt (restrict_mass (grow_inj h) (A *ᵥ v))).trans ?_
  have k : A *ᵥ v = A *ᵥ u + -(A *ᵥ (u-v)) := by rw [mulVec_sub,neg_sub,add_sub_cancel]
  change len (A *ᵥ v) ≤ _
  rw [k]
  refine (len_add ..).trans (add_le_add_right ?_ _)
  rw [len_neg]
  refine ((annihilate_bound X L).2 (u-v)).trans ?_
  rw [one_mul]
  apply Real.sqrt_le_sqrt
  rw [mass_out (grow_inj h)]
  exact sub_le_sub (p.mass_le L) le_rfl

theorem sc_limit (p : Full ψ) :
    Tendsto (fun K => SC (part K ψ)) atTop (𝓝 (pairOrder ψ)) := by
  let f := fun K => len (annihilate X K *ᵥ part K ψ)
  let r := fun K => Real.sqrt (1-mass (part K ψ))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self,Real.sqrt_zero] using (Tendsto.const_sub 1 p).sqrt
  have h (K : ℕ) : f K ≤ 1 :=
    ((annihilate_bound X K).2 _).trans (by rw [one_mul];exact len_small (p.mass_le K))
  obtain ⟨a,ha⟩ := almost_mono_limit h hr (fun _ => Real.sqrt_nonneg _) (fun _ _ d => ann_mono p d)
  have he : Tendsto (fun K => SC (part K ψ)) atTop (𝓝 (a^2)) := by
    simpa only [f,len_sq,SC_mass] using ha.pow 2
  rw [pairOrder,he.limUnder_eq]
  exact he

theorem cdw_limit (p : Full ψ) :
    Tendsto (fun K => CDW (part K ψ)) atTop (𝓝 (chargeOrder ψ)) := by
  have h : Monotone (fun K => CDW (part K ψ)) := by
    intro K L h
    simp only [CDW,mean]
    change (∑ s : Basis X K, stagger (grow h s)^2 * part L ψ (grow h s)^2) ≤ _
    rw [← sum_image (grow_inj h).injOn (f:=fun s => stagger s^2 * part L ψ s ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have b : BddAbove (Set.range fun K => CDW (part K ψ)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨K,rfl⟩
    apply le_trans _ (p.mass_le K)
    refine sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (stagger_box i) 2
  have he := tendsto_atTop_ciSup h b
  rw [chargeOrder,he.limUnder_eq]
  exact he

end HH

/- Normalized -/
open Finset Filter Topology
namespace HH

open Matrix

def cutUnit {X : Type} [Fintype X] [DecidableEq X] (K : ℕ) (ψ : Wave X) :=
  (len (part K ψ))⁻¹ • part K ψ

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}
    {d r E : ℝ}

theorem norm_factor (p : Full ψ) :
    Tendsto (fun K => (len (part K ψ))⁻¹ ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun K => len (part K ψ)) atTop (𝓝 1) := by
    simpa only [len,Real.sqrt_one] using (Tendsto.sqrt p)
  simpa only [inv_one,one_pow] using (h.inv₀ one_ne_zero).pow 2

theorem cut_mass (p : Full ψ) : ∀ᶠ K in atTop, mass (cutUnit K ψ) = 1 := by
  filter_upwards [Tendsto.eventually p (lt_mem_nhds zero_lt_one)] with K h
  exact normalize _ h

theorem cut_sector (s : InSector ψ d) (K : ℕ) : Sector (cutUnit K ψ) d := by
  intro i hi
  exact s K i (right_ne_zero_of_mul (show (len (part K ψ))⁻¹ * part K ψ i ≠ 0 from hi))

theorem cut_energy (p : Full ψ)
    (h : Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 E)) :
    Tendsto (fun K => ev (cutUnit K ψ) (ham K w t μ)) atTop (𝓝 E) := by
  simp only [cutUnit,ev_scale]
  simpa only [one_mul] using (norm_factor p).mul h

variable [Nonempty X]
end HH

/- Support -/
open Finset Filter Topology
namespace HH

open Matrix

def Supports (P : ℝ → ℝ) (x d r : ℝ) := ∀ y, P x + (y-x)*d ≤ P y+r

def LipschitzOne (P : ℝ → ℝ) := ∀ x y, |P y-P x| ≤ |y-x|

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}
    {d r E : ℝ}
    [Nonempty X]

theorem sector_field (s : Sector u d) :
    ev u (diagonal total) = (vol X * d)*mass u := by
  rw [ev_diag,mass,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u i = 0
  · simp [h]
  rw [density_total,s _ h,vol]

theorem move_charge (q : Full ψ) (s : InSector ψ d)
    (h : Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 E)) (ν : ℝ) :
    Tendsto (fun K => ev (part K ψ) (ham K w t ν)) atTop
      (𝓝 (E - (ν-μ)*(vol X * d))) := by
  have e (K : ℕ) : ev (part K ψ) (ham K w t ν) =
      ev (part K ψ) (ham K w t μ) - (ν-μ)*(vol X*d)*mass (part K ψ) := by
    simp only [ham,ev_sub,ev_smul,sector_field (s K)]
    ring
  simp only [e]
  simpa only [mul_one] using h.sub (Tendsto.const_mul ((ν-μ)*(vol X*d)) q)

theorem pressure_eq (w : Edge X → ℝ) (t μ : ℝ) :
    pressure w t μ * vol X = -groundE w t μ :=
  div_mul_cancel₀ _ (vol_pos X).ne'

end HH

/- Eigen -/
open Finset Filter Topology
namespace HH

open Matrix

theorem positive_row {Y : Type} [Fintype Y] [DecidableEq Y] {A : Op Y} {E : ℝ}
    (hs : Aᵀ = A) (h : ∀ u, E * mass u ≤ ev u A) (u : Vec Y) (i : Y) :
    ((A *ᵥ u) i - E*u i)^2 ≤ (A i i - E) * (ev u A - E*mass u) := by
  let v : Vec Y := Pi.single i 1
  let a := ev v A - E * mass v
  let b := v ⬝ᵥ (A *ᵥ u) - E*(v ⬝ᵥ u)
  have w : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  have g (x : ℝ) : 0 ≤ a * (x*x) + (2*b) * x + (ev u A - E*mass u) := by
    have l := h (u+x • v)
    unfold ev at l
    rw [mass_dot, mulVec_add,mulVec_smul] at l
    simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      w,dotProduct_comm u v,← mass_dot] at l
    unfold a b ev
    linarith only [l]
  have f := discrim_le_zero g
  have vv (x : Vec Y) : v ⬝ᵥ x = x i := by simp [v,dotProduct,Pi.single_apply]
  have ea : a = A i i - E := by simp only [a,v,ev_basis,mass_basis,mul_one]
  simp only [discrim,b,vv,ea] at f
  linarith only [f]

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}
    {d r E : ℝ}

omit [DecidableEq X] in
theorem exhausted (s : Site X → Label × ℕ) : ∃ K, ∃ i : Basis X K, number i = s := by
  let K := ∑ x, (s x).2
  have h (x : Site X) : (s x).2 ≤ K :=
    single_le_sum (f:=fun i => (s i).2) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact ⟨K,fun x => ((s x).1,⟨(s x).2,Nat.lt_succ_of_le (h x)⟩),rfl⟩

theorem Ground.eigen (hw : Budget w D) (g : Ground w t μ ψ d) : Eigen w t μ ψ := by
  intro s
  obtain ⟨M,i,rfl⟩ := exhausted s
  let E₀ := groundE w t μ
  let A := fun K => ham K w t μ
  let f := fun K => extendWave (A K *ᵥ part K ψ) (number i)
  let z := E₀ * ψ (number i)
  let err := fun K => (A M i i - E₀) * (ev (part K ψ) (A K) - E₀*mass (part K ψ))
  have hs : ∀ᶠ K in atTop, |f K-z| ≤ Real.sqrt (err K) := by
    filter_upwards [eventually_ge_atTop M] with K hK
    have a := positive_row (ham_sym K w t μ) (ray_lower hw t μ) (part K ψ) (grow hK i)
    rw [same_ham] at a
    have he : f K = (A K *ᵥ part K ψ) (grow hK i) := by
      unfold f extendWave
      rw [← number_grow hK,spread_on number_inj]
    rw [he]
    exact Real.abs_le_sqrt (by exact a)
  have he : Tendsto err atTop (𝓝 0) := by
    have k := g.2.2.sub (Tendsto.const_mul E₀ g.1)
    simpa only [E₀,mul_one,sub_self,mul_zero] using k.const_mul (A M i i - E₀)
  have e := he.sqrt
  rw [Real.sqrt_zero] at e
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hs.mono fun K h => by rw [Real.dist_eq];exact h) e

theorem covered (s : Finset (Site X → Label × ℕ)) :
    ∃ K, s ⊆ univ.image (number (X:=X) (K:=K)) := by
  have e : ∀ᶠ K in atTop, ∀ i ∈ s, ∃ a : Basis X K, number a = i := by
    rw [Finset.eventually_all]
    intro i _
    obtain ⟨M,j,rfl⟩ := exhausted i
    filter_upwards [eventually_ge_atTop M] with K h
    exact ⟨grow h j,number_grow h j⟩
  obtain ⟨K,hK⟩ := e.exists
  refine ⟨K,fun i hi => ?_⟩
  obtain ⟨a,rfl⟩ := hK i hi
  exact mem_image_of_mem _ (mem_univ a)

theorem cover_bound {f : (Site X → Label × ℕ) → ℝ} {c : ℝ} (h : ∀ i, 0 ≤ f i)
    (b : ∀ K, ∑ s : Basis X K, f (number s) ≤ c)
    (s : Finset (Site X → Label × ℕ)) : ∑ i ∈ s, f i ≤ c := by
  obtain ⟨K,hK⟩ := covered s
  refine (sum_le_sum_of_subset_of_nonneg hK (fun i _ _ => h i)).trans ?_
  rw [sum_image number_inj.injOn]
  exact b K

theorem Full.hasSum (p : Full ψ) : HasSum (fun s => ψ s ^ 2) 1 := by
  refine hasSum_of_isLUB_of_nonneg _ (fun i => sq_nonneg _) ⟨?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact cover_bound (f:=fun i => ψ i^2) (fun _ => sq_nonneg _) p.mass_le s
  · intro c hc
    apply le_of_tendsto p
    refine Eventually.of_forall fun K => ?_
    have e : ∑ s ∈ univ.image (number (X:=X) (K:=K)), ψ s^2 ≤ c :=
      hc (Set.mem_range_self _)
    rw [sum_image number_inj.injOn] at e
    exact e

end HH

/- Domain -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}
    {d r E : ℝ}

def shifted (K : ℕ) (w : Edge X → ℝ) (t μ : ℝ) :=
  remainder K w t μ + groundE w t μ • (1 : Op (Basis X K))

theorem domain_rows (hw : Budget w D) (g : Ground w t μ ψ d) (s : Basis X K) :
    Tendsto (fun L => extendWave (shifted L w t μ *ᵥ part L ψ) (number s))
    atTop (𝓝 (phononCost (number s) * ψ (number s))) := by
  have y := (g.eigen hw) (number s)
  let C := phononCost (number s)*ψ (number s)
  have x := (y.const_sub C).add_const (groundE w t μ * ψ (number s))
  rw [sub_add_cancel] at x
  refine x.congr' ?_
  filter_upwards [eventually_ge_atTop K] with L h
  change C - extendWave (ham L w t μ *ᵥ part L ψ) (number s) +
      groundE w t μ * ψ (number s) = _
  rw [← number_grow h s,extendWave,spread_on number_inj,extendWave,spread_on number_inj,
    energy_sum,shifted,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,mulVec_diagonal]
  change C - (C - _) + _ = _ + _
  rw [sub_sub_cancel];rfl

theorem domain_bound (hw : Budget w D) (g : Ground w t μ ψ d) (K : ℕ) :
    ∑ s : Basis X K, (phononCost (number s) * ψ (number s))^2 ≤
      (allowance X D t μ + |groundE w t μ|)^2 := by
  let F := fun L => shifted L w t μ *ᵥ part L ψ
  have k : Tendsto (fun L => ∑ s : Basis X K, (extendWave (F L) (number s))^2)
      atTop (𝓝 (∑ s : Basis X K, (phononCost (number s) * ψ (number s))^2)) :=
    tendsto_finsetSum _ fun s _ => (domain_rows hw g s).pow _
  apply le_of_tendsto k
  filter_upwards [eventually_ge_atTop K] with L h
  have hh : Bnd (shifted L w t μ) (allowance X D t μ + |groundE w t μ|) := by
    simpa only [shifted,mul_one] using
      (control hw L t μ).add ((Bnd.one (I:=Basis X L)).smul (groundE w t μ))
  change mass (part K (extendWave (F L))) ≤ _
  rw [partial_extend h]
  exact (restrict_mass (grow_inj h) (F L)).trans ((hh.sq _).trans
    (mul_le_of_le_one_right (sq_nonneg _) (g.1.mass_le _)))

theorem Ground.domain (hw : Budget w D) (g : Ground w t μ ψ d) : Domain ψ :=
  summable_of_sum_le (fun _ => sq_nonneg _) (cover_bound (fun _ => sq_nonneg _) (domain_bound hw g))

end HH

/- Physics -/
open Finset Filter Topology
namespace HH

open Matrix

theorem microscopic_proof : Microscopic :=
  ⟨fun u v => ⟨anti u v,car u v⟩,local_number,fun s j k => ⟨shift_orth s j k,shift_column s j k⟩,
    fun _ x => ⟨particle_charge x,atomic_level x⟩,fun K => ⟨electron_pair K,hopping K⟩,
    pair_vacuum,J_pos,Δ_gt,prop_sum⟩

theorem variational_proof : Variational := by
  intro X _ _ _ w D t μ b
  refine ⟨full_minimum b t μ,fun _ h => ⟨h.hasSum,cdw_limit h,sc_limit h,
    fun _ e => full_lower b h e⟩,fun _ _ g => ⟨g.domain b,g.eigen b⟩,?_⟩
  intro K u v h
  have r := add_le_add (ray_lower b t μ u) (ray_lower b t μ v)
  rwa [← mul_add,h,mul_one] at r

end HH

/- Parity -/
open Finset Filter Topology
namespace HH

open Matrix

def OddLocal (A : Op Label) := ∀ ⦃a b⦄, A a b ≠ 0 → sign a.1 = -sign b.1

variable {X : Type} [Fintype X] [DecidableEq X] {x y : Site X}
    {s t : Conf X Label} {A B : Op Label}

theorem annihilator_odd (u : Bool) : OddLocal (annihilator u) := by
  intro a b h
  rcases a with ⟨p,i⟩
  rcases b with ⟨q,j⟩
  cases p <;> cases q <;> cases u <;> simp [annihilator,unitM,sign] at h ⊢

theorem OddLocal.T (h : OddLocal A) : OddLocal Aᵀ := by
  intro a b g
  have := h (a:=b) (b:=a) g
  linarith

omit [DecidableEq X] in
@[simp] theorem before_self (x : Site X) : before x x = false := by
  cases x with | mk a i => cases a <;> simp [before]

omit [DecidableEq X] in
theorem before_opposite (h : x ≠ y) : sign (before x y) = -sign (before y x) := by
  have a : Function.Injective (rank (I:=X)) :=
    fun _ _ eq => (Fintype.equivFin X).injective (Fin.ext eq)
  rcases x with ⟨p,i⟩
  rcases y with ⟨q,j⟩
  cases p <;> cases q <;> simp [before,sign] at h ⊢
  all_goals have z' := a.ne h; split_ifs <;> first | norm_num
  all_goals omega

omit [DecidableEq X] in
theorem prefix_square (x : Site X) (s : Conf X Label) : prefixSign x s * prefixSign x s = 1 := by
  have a : |prefixSign x s| = 1 := by simp [prefixSign,Finset.abs_prod,apply_ite abs]
  rw [← sq,← sq_abs,a,one_pow]

theorem local_support (h : loc x A s t ≠ 0) :
    (∀ z, z ≠ x → s z = t z) ∧ A (s x) (t x) ≠ 0 := by
  simp only [loc,embed,of_apply] at h
  split at h
  next q =>
    refine ⟨fun z a => ?_,h⟩
    simpa only [Function.update_of_ne a] using congrFun q z
  · exact (h rfl).elim

theorem prefix_flip (h : OddLocal A) (v : loc x A s t ≠ 0) (y : Site X) :
    prefixSign y s = sign (before x y) * prefixSign y t := by
  obtain ⟨q,r⟩ := local_support v
  unfold prefixSign
  rw [← Fintype.prod_ite_eq x (fun _ => sign (before x y)) (M:=ℝ)]
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun z _ => ?_
  by_cases j : z = x
  · subst z;rw [h r];cases before x y <;> cases (t x).1 <;> simp [sign]
  · simp [q z j,Ne.symm j]

theorem prefix_cross (h : OddLocal A) (x y : Site X) :
    diagonal (prefixSign y) * loc x A = sign (before x y) • (loc x A * diagonal (prefixSign y)) := by
  ext s t
  rw [diagonal_mul,Matrix.smul_apply,mul_diagonal,smul_eq_mul]
  by_cases v : loc x A s t = 0
  · simp [v]
  rw [prefix_flip h v];ring

theorem prefix_local (h : OddLocal A) (x : Site X) :
    diagonal (prefixSign x) * loc x A = loc x A * diagonal (prefixSign x) := by
  simpa [sign] using prefix_cross h x x

theorem fermion_T (x : Site X) (u : Bool) :
    (fermion x u)ᵀ = loc x (annihilator u)ᵀ * diagonal (prefixSign x) := by
  rw [fermion,transpose_mul,diagonal_transpose,loc_T,prefix_local (annihilator_odd u).T]

end HH

/- Fermions -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {x y : Site X}
    {A B : Op Label}

theorem signed_mul (x y : Site X) (A : Op Label) (h : OddLocal B) :
    loc x A * diagonal (prefixSign x) * (loc y B * diagonal (prefixSign y)) =
      sign (before y x) • (loc x A * loc y B * (diagonal (prefixSign x) * diagonal (prefixSign y))) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (diagonal _),prefix_cross h]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]

theorem signed_local (x : Site X) (A : Op Label) (h : OddLocal B) :
    loc x A * diagonal (prefixSign x) * (loc x B * diagonal (prefixSign x)) =
      loc x (A * B) := by
  rw [signed_mul x x A h,loc_mul,diagonal_mul_diagonal]
  simp [sign,prefix_square]

theorem signed_off (h : x ≠ y) (a : OddLocal A) (b : OddLocal B) :
    loc x A * diagonal (prefixSign x) * (loc y B * diagonal (prefixSign y)) +
      loc y B * diagonal (prefixSign y) * (loc x A * diagonal (prefixSign x)) = 0 := by
  rw [signed_mul _ _ _ b,signed_mul _ _ _ a,loc_comm h,before_opposite h,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm,neg_smul,add_neg_cancel]

theorem loc_nil (x : Site X) : loc x (0 : Op Label) = 0 := by
  ext s t; simp [loc,embed]

theorem lattice_anti (x y : Site X) (u v : Bool) :
    fermion x u * fermion y v + fermion y v * fermion x u = 0 := by
  by_cases h : x = y
  · subst y
    rw [fermion,fermion,signed_local _ _ (annihilator_odd v),
      signed_local _ _ (annihilator_odd u),← loc_add,anti,loc_nil]
  exact signed_off h (annihilator_odd u) (annihilator_odd v)

theorem lattice_car (x y : Site X) (u v : Bool) :
    fermion x u * (fermion y v)ᵀ + (fermion y v)ᵀ * fermion x u =
      if x = y ∧ u = v then 1 else 0 := by
  rw [fermion_T,fermion]
  by_cases h : x = y
  · subst y
    rw [signed_local _ _ (annihilator_odd v).T,signed_local _ _ (annihilator_odd u),
      ← loc_add,car]
    by_cases k : u = v
    · simp only [k,ite_true,true_and]
      exact (place_law x).one
    simp [k,loc_nil]
  rw [ite_eq_right (fun q => h q.1)]
  exact signed_off h (annihilator_odd u) (annihilator_odd v).T

theorem lattice_number (x : Site X) (u : Bool) :
    (fermion x u)ᵀ * fermion x u = diagonal fun s => occupation u (s x) := by
  rw [fermion_T,fermion,signed_local _ _ (annihilator_odd u),local_number,loc_diag]

end HH

/- Between -/
open Finset Filter Topology
namespace HH

open Matrix

def middle {X : Type} [Fintype X] (e : Edge X) (s : Conf X Label) :=
  ∏ x, if before (left e) x && before x (right e) then sign (s x).1 else 1

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}

omit [DecidableEq X] in
theorem middle_string (e : Edge X) (s : Basis X K) :
    middle e (labels s) = string e s := by
  rw [middle,Fintype.prod_prod_type,Fintype.prod_bool]
  simp [before,string,left,right,labels,mul_comm]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_
  · change (if decide (rank e.1 < rank i) then sign (s (false,i)).1.1 else 1) = _
    simp
  · change (if decide (rank e.2 < rank i) then sign (s (true,i)).1.1 else 1) = _
    simp

omit [DecidableEq X] in
theorem prefixes (e : Edge X) (s : Conf X Label) :
    prefixSign (left e) s * prefixSign (right e) s = sign (s (left e)).1 * middle e s := by
  classical
  unfold prefixSign middle
  rw [← Fintype.prod_ite_eq (left e) (fun z => sign (s z).1) (M:=ℝ),
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rcases x with ⟨p,i⟩
  cases p
  · by_cases h : i = e.1
    · simp [h,left,right,before]
    have a : rank i ≠ rank e.1 := fun q => h ((Fintype.equivFin X).injective (Fin.ext q))
    rcases lt_or_gt_of_ne a with h'|h'
    · simp [left,right,before,Ne.symm h,h',not_lt_of_ge h'.le]
    · simp [left,right,before,Ne.symm h,h',not_lt_of_ge h'.le]
  · simp [left,right,before]

def rawHop (u : Bool) :=
  tensor ((annihilator u)ᵀ * diagonal (fun x => sign x.1)) (annihilator u)

theorem bare_bond (e : Edge X) (u : Bool) :
    (fermion (left e) u)ᵀ * fermion (right e) u = bond e (rawHop u) * diagonal (middle e) := by
  have h : sign (before (right e) (left e)) = 1 := rfl
  rw [fermion_T,fermion,signed_mul _ _ _ (annihilator_odd u),h,one_smul,diagonal_mul_diagonal]
  simp only [prefixes]
  rw [← diagonal_mul_diagonal,rawHop,tensor_on,loc_mul,loc_diag,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (loc (right e) (annihilator u))]
  rw [← loc_diag (left e) (fun x : Label => sign x.1),loc_comm (rl e e),← Matrix.mul_assoc]

end HH

/- Ortho -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {Y : Type} [Fintype Y] [DecidableEq Y] {A U V : Op Y} {v u : Vec Y}

theorem Ortho.mass_eq (h : Ortho U) (i : Y) : mass (U i) = 1 := by
  rw [mass_dot,h,ite_eq_left rfl]

theorem Ortho.right (h : Ortho U) : U*Uᵀ = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact h i j

theorem Ortho.left (h : Ortho U) : Uᵀ*U = 1 := mul_eq_one_comm.mp h.right

theorem Ortho.T (h : Ortho U) : Ortho Uᵀ := by
  intro i j
  have e := congrArg (fun B : Op Y => B i j) h.left
  rw [Matrix.one_apply] at e
  exact e

theorem Ortho.dot (h : Ortho U) (u v : Vec Y) :
    ∑ i, (U i ⬝ᵥ u) * (U i ⬝ᵥ v) = u ⬝ᵥ v := by
  change (U *ᵥ u) ⬝ᵥ (U *ᵥ v) = _
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h.left,one_mulVec]

theorem Ortho.parseval (h : Ortho U) (v : Vec Y) : ∑ i, (U i ⬝ᵥ v)^2 = mass v := by
  simp only [sq,h.dot,← mass_dot]

theorem resolves_of_eigs (h : Ortho U) (d : Y → ℝ) (e : ∀ i, A *ᵥ U i = d i • U i) :
    Resolves A U := by
  refine ⟨h,fun i => ?_⟩
  rw [ev,e,dotProduct_smul,h,ite_eq_left rfl,smul_eq_mul,mul_one]

theorem resolves_sym (h : Aᵀ = A) : ∃ U, Resolves A U := by
  obtain ⟨V,d,a,b,e⟩ := Mirror.spectral h
  have i : Ortho Vᵀ := by
    intro i j
    have t := congrArg (fun B : Op Y => B i j) a
    rw [Matrix.one_apply] at t
    exact t
  have g : A*V = V*diagonal d := by rw [e,Matrix.mul_assoc,a,mul_one]
  refine ⟨Vᵀ,resolves_of_eigs i d ?_⟩
  intro y
  funext x
  change (A*V) x y = d y * V x y
  rw [g,Matrix.mul_diagonal,mul_comm]

theorem Resolves.expect (h : Resolves A U) (a : Aᵀ = A) (v : Vec Y) :
    ∑ i, ev (U i) A * (U i ⬝ᵥ v)^2 = ev v A := by
  rw [show ev v A = v ⬝ᵥ (A *ᵥ v) from rfl,← h.1.dot v]
  refine sum_congr rfl fun i _ => ?_
  rw [show (U i) ⬝ᵥ (A *ᵥ v) = (A *ᵥ U i) ⬝ᵥ v by
    rw [dotProduct_mulVec,← mulVec_transpose,a],h.2,smul_dotProduct,smul_eq_mul]
  ring

end Heat
end HH
