module

public import Holstein.Fock06

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- FixedFlow -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Fixed

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K L : ℕ}
    {w : Edge X → ℝ} {t μ D d ε r : ℝ} {A : Op (Basis X K)}
    {u v : Vec (Basis X K)}

variable {h x y : ℝ}

omit [Nonempty X] [DecidableEq X] in
theorem sector_basis (s : Basis X K) (g : density s = d) :
    Sector (Pi.single s 1) d := by
  intro i hi
  by_cases a : i = s
  · exact a.symm ▸ g
  · exact (hi (by simp [a])).elim

end Fixed
end HH

/- FixedAverage -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Fixed
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

variable {d C S H κ ε : ℝ}

theorem block_positive (hd : d ∈ charges X) (a : Frame w t U) (μ β : ℝ) :
    0 < blockZ w t μ β U d := by
  obtain ⟨s,_,g⟩ := mem_image.mp hd
  exact (exp_pos _).trans_le (block_lower a (mass_basis (grow (Nat.zero_le K) s))
    (sector_basis _ g) μ β)

end Fixed
end HH

/- Compression -/
open Finset Filter Topology
namespace HH

open Matrix

structure Compression {X : Type} [Fintype X] [DecidableEq X]
    (A : ∀ k, Op (Basis X k)) : Prop where
  bnd : ∀ k, Bnd (A k) 1
  same : ∀ ⦃k l⦄ (h : k ≤ l) (s t : Basis X k), A l (grow h s) (grow h t) = A k s t

def intensity {X : Type} [Fintype X] [DecidableEq X] (A : ∀ k, Op (Basis X k))
    (ψ : Wave X) := limUnder atTop fun k => mass (A k *ᵥ part k ψ)

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {A B : ∀ k, Op (Basis X k)} {ψ : Wave X}

theorem Compression.upper (a : Compression A) (p : Full ψ) (h : K ≤ L) :
    len (A K *ᵥ part K ψ) ≤ len (A L *ᵥ part L ψ) +
      Real.sqrt (1-mass (part K ψ)) := by
  let u := part L ψ
  let v := spread (grow h) (u ∘ grow h)
  let U := A L
  have e : (U *ᵥ v) ∘ grow h = A K *ᵥ part K ψ :=
    spread_mul (grow_inj h) (a.same h) _
  rw [← e]
  refine (Real.sqrt_le_sqrt (restrict_mass (grow_inj h) (U *ᵥ v))).trans ?_
  have k : U *ᵥ v = U *ᵥ u + -(U *ᵥ (u-v)) := by rw [mulVec_sub,neg_sub,add_sub_cancel]
  change len (U *ᵥ v) ≤ _
  rw [k]
  refine (len_add ..).trans (add_le_add_right ?_ _)
  rw [len_neg]
  refine ((a.bnd L).2 (u-v)).trans ?_
  rw [one_mul]
  apply Real.sqrt_le_sqrt
  rw [mass_out (grow_inj h)]
  exact sub_le_sub (p.mass_le L) le_rfl

theorem Compression.limit (b : Compression A) (p : Full ψ) :
    Tendsto (fun k => mass (A k *ᵥ part k ψ)) atTop (𝓝 (intensity A ψ)) := by
  let f := fun K => len (A K *ᵥ part K ψ)
  let r := fun K => Real.sqrt (1-mass (part K ψ))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self,Real.sqrt_zero] using (Tendsto.const_sub 1 p).sqrt
  have h (K : ℕ) : f K ≤ 1 :=
    ((b.bnd K).2 _).trans (by rw [one_mul];exact len_small (p.mass_le K))
  obtain ⟨a,ha⟩ := almost_mono_limit h hr (fun _ => Real.sqrt_nonneg _) (fun _ _ d => b.upper p d)
  have he : Tendsto (fun K => mass (A K *ᵥ part K ψ)) atTop (𝓝 (a^2)) := by
    simpa only [f,len_sq] using ha.pow 2
  rw [intensity,he.limUnder_eq]
  exact he

theorem Compression.valid (b : Compression A) :
    Heat.Compatible (fun k => (A k)ᵀ * A k) (fun _ v => intensity A (extendWave v)) := by
  refine ⟨fun k => ?_,?_,?_⟩
  · simpa only [mul_one] using ((b.bnd k).T.mul (b.bnd k))
  · intro i j h v _
    simp only [ev_mul,transpose_transpose,← mass_dot,Heat.pad_part h]
    refine le_trans ?_ (restrict_mass (grow_inj h) _)
    rw [spread_mul (grow_inj h) (b.same h)]
  · intro i v hv
    simp only [ev_mul,transpose_transpose,← mass_dot]
    exact b.limit (Heat.extend_full hv)

def midProbe {X : Type} [Fintype X] [DecidableEq X] (A B : ∀ k, Op (Basis X k))
    (k : ℕ) := ((2:ℝ)⁻¹) • (A k + B k)

theorem Compression.mid (a : Compression A) (b : Compression B) :
    Compression (midProbe A B) := by
  constructor
  · intro k
    exact (((a.bnd k).add (b.bnd k)).smul _).mono (by norm_num)
  · intro k l h s t
    simp only [midProbe,Matrix.smul_apply,Matrix.add_apply,a.same h,b.same h]

theorem polarization (A B : ∀ k, Op (Basis X k)) (v : Vec (Basis X K)) :
    (A K *ᵥ v) ⬝ᵥ (B K *ᵥ v) = 2 * mass (midProbe A B K *ᵥ v) -
      (mass (A K *ᵥ v) + mass (B K *ᵥ v))/2 := by
  rw [midProbe,smul_mulVec,add_mulVec,mass_scale]
  simp only [mass_dot,dotProduct_add,
    add_dotProduct,dotProduct_comm (B K *ᵥ v) (A K *ᵥ v)]
  ring

end HH

/- Correlator -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {A B : ∀ k, Op (Basis X k)} {ψ : Wave X}

theorem probe_ok (b : Bool) (x : Site X) : Compression (probe b x) := by
  cases b
  · refine ⟨fun k => Bnd.diag zero_le_one (fun s => ?_),?_⟩
    · rw [abs_mul,sign_abs,one_mul];exact charge_box _
    · intro k l h s t
      simp only [probe,Bool.false_eq_true,ite_false,diagonal_apply,(grow_inj h).eq_iff];rfl
  · exact ⟨fun k => (pair_bound k).loc' x,fun _ _ h => same_pair h x⟩

theorem corr_limit (b : Bool) (p : Full ψ) (x y : Site X) :
    ∃ z, Tendsto (fun K => correlation b (part K ψ) x y) atTop (𝓝 z) := by
  have a := probe_ok b x
  have c := probe_ok b y
  simp only [correlation,polarization (probe b x) (probe b y)]
  exact ⟨_,(((a.mid c).limit p).const_mul 2).sub (((a.limit p).add (c.limit p)).div_const 2)⟩

theorem correlation_bound (b : Bool) (v : Vec (Basis X K)) (h : mass v ≤ 1) (x y : Site X) :
    |correlation b v x y| ≤ 1 := by
  have r (i : Site X) : len (probe b i K *ᵥ v) ≤ 1 :=
    ((probe_ok b i).bnd K).2 v |>.trans (by rw [one_mul];exact len_small h)
  exact (cs ..).trans ((mul_le_of_le_one_left (len_nonneg _) (r x)).trans (r y))

theorem cdw_vector (v : Vec (Basis X K)) (s : Basis X K) :
    avg (fun i => (probe false i K *ᵥ v) s) = stagger s * v s := by
  simp only [probe,Bool.false_eq_true,ite_false,mulVec_diagonal,avg_mul]
  rw [avg_prod,avg,Fintype.sum_bool,show size Bool = 2 by simp [size]]
  simp only [sign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,stagger,sublattice]
  rw [show (avg fun i => -charge (s (true,i))) = -(avg fun i => charge (s (true,i))) by
    simp [avg,sum_neg_distrib,neg_div]]
  ring

theorem ordering_mean (b : Bool) (v : Vec (Basis X K)) :
    grand (correlation b v) = if b then SC v else CDW v := by
  rw [show correlation b v = fun x y => (probe b x K *ᵥ v) ⬝ᵥ (probe b y K *ᵥ v) from rfl,
    ← avg_dot (fun x => probe b x K *ᵥ v) (fun x => probe b x K *ᵥ v), ← mass_dot]
  cases b
  · simp only [Bool.false_eq_true,ite_false,mass,cdw_vector,CDW,mean,mul_pow]
  · rfl

end HH

/- OrderMatrix -/
open Finset Filter Topology
namespace HH

open Matrix

def ValidMatrix {X : Type} [Fintype X] (M : Op (Site X)) :=
  Mᵀ = M ∧ (∀ x y, |M x y| ≤ 1) ∧ (∀ v, 0 ≤ ev v M)

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} {ψ : Wave X}
    {M : Op (Site X)} {F : ℕ → Op (Site X)} {a : ℝ}

theorem correlation_pos (b : Bool) (v : Vec (Basis X K)) (u : Vec (Site X)) :
    0 ≤ ev u (of (correlation b v)) := by
  let A : Matrix (Basis X K) (Site X) ℝ := of fun s x => (probe b x K *ᵥ v) s
  have h : of (correlation b v) = Aᵀ * A := by ext i j; rfl
  rw [h,ev,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,← mass_dot]
  exact mass_nonneg _

theorem correlation_valid (b : Bool) (v : Vec (Basis X K)) (h : mass v ≤ 1) :
    ValidMatrix (of (correlation b v)) := by
  refine ⟨?_,correlation_bound b v h,correlation_pos b v⟩
  ext x y
  exact dotProduct_comm ..

omit [DecidableEq X] in
theorem uniform_ev (M : Op (Site X)) [Nonempty X] :
    ev (fun _ => 1) M = vol X * (vol X * grand M) := by
  change ev (fun _ => 1) M = vol X * (vol X * avg (fun x => avg (fun y => M x y)))
  rw [show vol X = size (Site X) from (size_sites X).symm,avg_sum_eq]
  simp only [ev,mulVec,dotProduct,one_mul,mul_one,Finset.mul_sum,avg_sum_eq]

theorem large_eigen [Nonempty X] (h : Mᵀ = M) :
    ∃ r : ℝ, ∃ u, mass u = 1 ∧ M *ᵥ u = r • u ∧ grand M * vol X ≤ r := by
  obtain ⟨u,m⟩ := min_exists (-M)
  let r := ev u (-M)
  have q : (-M)ᵀ = -M := by rw [transpose_neg,h]
  refine ⟨-r,u,m.1,?_,?_⟩
  · funext x
    have g := m.stationary q (Pi.single x 1)
    change _ = r * _ at g
    simp only [neg_mulVec,single_dotProduct,Pi.neg_apply,one_mul] at g
    simp only [Pi.smul_apply,smul_eq_mul]
    linarith only [g]
  · have e := m.ray (fun _ => 1)
    have k : mass (fun _ : Site X => (1:ℝ)) = vol X := by simp [mass,vol,Site,size]
    have f (v : Vec (Site X)) : ev v (-M) = -ev v M := by
      rw [ev,neg_mulVec,dotProduct_neg,ev]
    change r * _ ≤ _ at e
    rw [k,f,uniform_ev] at e
    apply le_of_mul_le_mul_left _ (vol_pos X)
    linarith only [e]

end HH

/- WaveOrder -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} {ψ : Wave X}
    {M : Op (Site X)} {F : ℕ → Op (Site X)} {a : ℝ}

omit [DecidableEq X] in
theorem limit_grand (h : ∀ x y, Tendsto (fun k => F k x y) atTop (𝓝 (M x y))) :
    Tendsto (fun k => grand (F k)) atTop (𝓝 (grand M)) :=
  (tendsto_finsetSum _ fun x _ =>
    (tendsto_finsetSum _ fun y _ => h x y).div_const _).div_const _

theorem limit_order [Nonempty X] (v : ∀ k, ValidMatrix (F k))
    (h : ∀ x y, Tendsto (fun k => F k x y) atTop (𝓝 (M x y)))
    (d : Tendsto (fun k => grand (F k)) atTop (𝓝 a)) : OrderMatrix a M := by
  rw [← tendsto_nhds_unique (limit_grand h) d]
  have g : Mᵀ = M := by
    ext x y
    exact tendsto_nhds_unique ((h y x).congr' (Eventually.of_forall fun k =>
      congrArg (fun A : Op (Site X) => A x y) (v k).1)) (h x y)
  refine ⟨g,fun x y => le_of_tendsto (h x y).abs
    (Eventually.of_forall fun k => (v k).2.1 x y),?_,rfl,large_eigen g⟩
  intro u
  have e : Tendsto (fun k => ev u (F k)) atTop (𝓝 (ev u M)) :=
    tendsto_finsetSum _ fun i _ =>
      (tendsto_finsetSum _ fun j _ => (h i j).mul_const (u j)).const_mul (u i)
  exact ge_of_tendsto e (Eventually.of_forall fun k => (v k).2.2 u)

theorem wave_order : WaveOrder := by
  intro X _ _ _ ψ p b
  choose M g using corr_limit b p
  refine ⟨of M,limit_order (F:=fun k => of (correlation b (part k ψ)))
    (fun k => correlation_valid b _ (p.mass_le k)) g ?_,g⟩
  change Tendsto (fun k => grand (correlation b (part k ψ))) _ _
  simp only [ordering_mean]
  cases b
  · exact cdw_limit p
  · exact sc_limit p

end HH

/- ThermalMean -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {Y : Type} [Fintype Y] [Nonempty Y] (A U : Op Y) (β : ℝ)

theorem av_le {f g : Y → ℝ} (h : ∀ i, f i ≤ g i) :
    average A U β f ≤ average A U β g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (prob_pos ..).le

theorem av_const (c : ℝ) : average A U β (fun _ => c) = c := by
  rw [average,← Finset.sum_mul,prob_sum,one_mul]
omit [Nonempty Y] in
theorem av_add (f g : Y → ℝ) : average A U β (fun i => f i + g i) =
    average A U β f + average A U β g := by simp [average,mul_add,sum_add_distrib]
omit [Nonempty Y] in
theorem av_sub (f g : Y → ℝ) : average A U β (fun i => f i - g i) =
    average A U β f - average A U β g := by simp [average,mul_sub,sum_sub_distrib]
omit [Nonempty Y] in
theorem av_mul (f : Y → ℝ) (x : ℝ) : average A U β (fun i => f i * x) =
    average A U β f * x := by simp [average,Finset.sum_mul,mul_assoc]
omit [Nonempty Y] in
theorem av_scale (f : Y → ℝ) (x : ℝ) : average A U β (fun i => x * f i) =
    x * average A U β f := by
  simp only [average,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end Heat
end HH

/- HeatCorrelator -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)} {d C S : ℝ}

omit [Nonempty X] in
theorem hot_valid (a : Frame w t U) (β μ : ℝ) (b : Bool) :
    ValidMatrix (hotCorrelation w t β μ U b) := by
  let A := ham K w t μ
  refine ⟨?_,?_,?_⟩
  · ext x y
    simp only [hotCorrelation,transpose_apply,of_apply,correlation]
    exact congrArg (average A U β) (funext fun i => dotProduct_comm ..)
  · intro x y
    have h (i : Basis X K) := abs_le.mp (correlation_bound b _ (a.norm i).le x y)
    exact abs_le.mpr ⟨(av_const A U β _).symm.le.trans (av_le A U β fun i => (h i).1),
      (av_le A U β fun i => (h i).2).trans_eq (av_const A U β _)⟩
  · intro v
    have h : hotCorrelation w t β μ U b =
        ∑ i, prob A U β i • (of (correlation b (U i)) : Op (Site X)) := by
      ext x y; simp only [hotCorrelation,average,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,of_apply,A]
    rw [h,ev_sum]
    exact sum_nonneg fun i _ => by
      rw [ev_smul];exact mul_nonneg (prob_pos ..).le (correlation_pos ..)

omit [Nonempty X] in
theorem hot_grand (w : Edge X → ℝ) (t β μ : ℝ) (U : Op (Basis X K)) (b : Bool) :
    grand (hotCorrelation w t β μ U b) =
      average (ham K w t μ) U β fun i => if b then SC (U i) else CDW (U i) := by
  change (avg fun x => avg fun y => hotCorrelation w t β μ U b x y) = _
  simp only [← ordering_mean,grand,hotCorrelation,of_apply,average,avg_sum,mul_avg]

theorem hot_intensity {A : ∀ k, Op (Basis X k)} (h : Compression A) (hw : Budget w D)
    (t μ : ℝ) (hb : 1 ≤ β) :
    ∃ z : ℝ, ∀ R : ∀ i, Op (Basis X i), (∀ i, Frame w t (R i)) →
      Tendsto (fun k => average (ham k w t μ) (R k) β
        fun i => mass (A k *ᵥ R k i)) atTop (𝓝 z) := by
  obtain ⟨z,g⟩ := observed (t:=t) hw hb μ h.valid
  refine ⟨z,fun R a => ?_⟩
  simpa only [ev_mul,transpose_transpose,← mass_dot] using (g R a).2

theorem hot_limit (hw : Budget w D) (t μ : ℝ) (hb : 1 ≤ β) (b : Bool) (x y : Site X) :
    ∃ z : ℝ, ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) →
      Tendsto (fun k => hotCorrelation w t β μ (R k) b x y) atTop (𝓝 z) := by
  have a := probe_ok b x
  have c := probe_ok b y
  obtain ⟨p,f⟩ := hot_intensity a hw t μ hb
  obtain ⟨q,g⟩ := hot_intensity c hw t μ hb
  obtain ⟨r,l⟩ := hot_intensity (a.mid c) hw t μ hb
  refine ⟨2*r-(p+q)*2⁻¹,fun R j => ?_⟩
  simp only [hotCorrelation,of_apply,correlation,polarization (probe b x) (probe b y),
    div_eq_mul_inv,av_sub,av_mul,av_scale,av_add]
  exact ((l R j).const_mul 2).sub (((f R j).add (g R j)).mul_const _)

end Heat
end HH

/- CanonicalMatrix -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Fixed
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t μ β D d C S : ℝ} {U : Op (Basis X K)} [Nonempty X] {R : ∀ k, Op (Basis X k)}

theorem canonical_valid (hd : d ∈ charges X) (a : Frame w t U)
    (μ β : ℝ) (b : Bool) : ValidMatrix (canonicalMatrix w t μ β d U b) := by
  let p (i) := (if density i = d then Heat.weight (ham K w t μ) U β i else 0) /
    blockZ w t μ β U d
  have e := block_positive hd a μ β
  have l (i) : 0 ≤ p i := by
    unfold p;split
    · exact (div_pos (weight_pos ..) e).le
    simp
  have v : ∑ i, p i = 1 := by
    unfold p
    rw [← Finset.sum_div]
    exact div_self e.ne'
  have m : canonicalMatrix w t μ β d U b =
      ∑ i, p i • (of (correlation b (U i)) : Op (Site X)) := by
    ext x y
    simp only [p,canonicalMatrix,of_apply,conditioned,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,div_mul_eq_mul_div,Finset.sum_div]
  rw [m]
  refine ⟨?_,?_,?_⟩
  · ext x y
    simp only [transpose_apply,Matrix.sum_apply,Matrix.smul_apply,of_apply]
    exact sum_congr rfl fun i _ => congrArg (p i • ·) (dotProduct_comm ..)
  · intro x y
    simp only [Matrix.sum_apply,Matrix.smul_apply,of_apply,smul_eq_mul]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ v.le)
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (l i)]
    exact mul_le_of_le_one_right (l i) (correlation_bound b _ (a.norm i).le x y)
  intro u
  rw [ev_sum]
  exact sum_nonneg fun i _ => by
    rw [ev_smul];exact mul_nonneg (l i) (correlation_pos ..)

omit [Nonempty X] in
theorem canonical_grand (w : Edge X → ℝ) (t μ β d : ℝ)
    (U : Op (Basis X K)) (b : Bool) :
    grand (canonicalMatrix w t μ β d U b) =
      conditioned w t μ β d U fun i => if b then SC (U i) else CDW (U i) := by
  change (avg fun x => avg fun y => canonicalMatrix w t μ β d U b x y) = _
  simp only [← ordering_mean,grand,canonicalMatrix,of_apply,conditioned,
    avg_sum,avg_mul,mul_avg,div_eq_mul_inv]

end Fixed
end HH

/- CanonicalCorrelations -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Fixed
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t μ β D d C S : ℝ} {U : Op (Basis X K)} [Nonempty X] {R : ∀ k, Op (Basis X k)}

omit [Nonempty X] in
theorem balance3 (w : Edge X → ℝ) (t μ β d : ℝ) (U : Op (Basis X K))
    (f g h : Basis X K → ℝ) :
    conditioned w t μ β d U (fun i => 2 * f i - (g i + h i) / 2) =
      2 * conditioned w t μ β d U f -
      (conditioned w t μ β d U g + conditioned w t μ β d U h) / 2 := by
  let W := fun i => if density i = d then Heat.weight (ham K w t μ) U β i else 0
  have e (i) : W i * (2*f i - (g i+h i)/2) =
      2*(W i*f i) - (W i*g i + W i*h i)/2 := by ring
  unfold conditioned
  change (∑ i, W i * (2*f i - (g i+h i)/2)) / _ = _
  simp only [e,sum_sub_distrib,← Finset.sum_div,sum_add_distrib,← Finset.mul_sum]
  unfold W
  ring

theorem fixed_intensity {A : ∀ k, Op (Basis X k)} (h : Compression A) (hw : Budget w D)
    (t μ : ℝ) (hb : 1 ≤ β) (hd : d ∈ charges X) :
    ∃ z : ℝ, ∀ R : ∀ i, Op (Basis X i), (∀ i, Frame w t (R i)) →
      Tendsto (fun k => conditioned w t μ β d (R k)
        fun i => mass (A k *ᵥ R k i)) atTop (𝓝 z) := by
  obtain ⟨z,g⟩ := restricted_limit hw hb hd t μ h.valid
  refine ⟨z,fun R a => ?_⟩
  simpa only [ev_mul,transpose_transpose,← mass_dot] using (g R a).2

theorem canonical_limit (hw : Budget w D) (t μ : ℝ) (hb : 1 ≤ β) (hd : d ∈ charges X)
    (b : Bool) (x y : Site X) :
    ∃ z : ℝ, ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) →
      Tendsto (fun k => canonicalMatrix w t μ β d (R k) b x y) atTop (𝓝 z) := by
  have a := probe_ok b x
  have c := probe_ok b y
  obtain ⟨p,f⟩ := fixed_intensity a hw t μ hb hd
  obtain ⟨q,g⟩ := fixed_intensity c hw t μ hb hd
  obtain ⟨r,l⟩ := fixed_intensity (a.mid c) hw t μ hb hd
  refine ⟨2*r-(p+q)/2,fun R j => ?_⟩
  simp only [canonicalMatrix,of_apply,correlation,polarization (probe b x) (probe b y),balance3]
  exact ((l R j).const_mul 2).sub (((f R j).add (g R j)).div_const 2)

theorem matrix_order (hw : Budget w D) (μ : ℝ) (hb : 1 ≤ β) (hd : d ∈ charges X)
    (h : CanonicalGibbs w t β d C S) (b : Bool) :
    ∃ M : Op (Site X), OrderMatrix (if b then S else C) M ∧
      ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) → ∀ x y,
        Tendsto (fun k => canonicalMatrix w t μ β d (R k) b x y) atTop (𝓝 (M x y)) := by
  choose M e using canonical_limit hw t μ hb hd b
  choose R a using fun i => exists_frame i w t
  refine ⟨of M,limit_order (F:=fun k => canonicalMatrix w t μ β d (R k) b)
    (fun k => canonical_valid hd (a k) μ β b) (fun x y => e x y R a) ?_,fun U f x y => e x y U f⟩
  simp only [canonical_grand]
  cases b
  · exact ((h μ).2 R a).2.1
  · exact ((h μ).2 R a).2.2.2

end Fixed
end HH

/- ChargeMoments -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

omit [Nonempty X] in
theorem block_sum (w : Edge X → ℝ) (t μ β : ℝ) (U : Op (Basis X K)) (f : ℝ → ℝ) :
    ∑ q ∈ charges X, blockZ w t μ β U q * f q =
    ∑ i, weight (ham K w t μ) U β i * f (density i) := by
  simp only [blockZ,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [charge_mem]

theorem canon_sum (hw : Budget w D) (t μ : ℝ) (hβ : 1 ≤ β) :
    ∑ q ∈ charges X, canonZ w t μ β q = partition w t μ β := by
  choose R h using fun k => exists_frame k w t
  refine tendsto_nhds_unique ?_ (partition_limit hw hβ h μ)
  have e (k : ℕ) : Z (ham k w t μ) (R k) β =
      ∑ q ∈ charges X, blockZ w t μ β (R k) q := by
    simpa [Z] using (block_sum w t μ β (R k) (fun _ => 1)).symm
  simp only [e]
  exact tendsto_finsetSum _ fun q _ => canonZ_limit hw hβ h μ q

theorem canon_tilt (hw : Budget w D) (hβ : 1 ≤ β) (t μ ν q : ℝ) :
    canonZ w t ν β q = canonZ w t μ β q * exp (β*vol X*(ν-μ)*q) := by
  choose R h using fun k => exists_frame k w t
  refine tendsto_nhds_unique (canonZ_limit hw hβ h ν q) ?_
  refine ((canonZ_limit hw hβ h μ q).mul_const _).congr' (Eventually.of_forall ?_)
  intro k
  change blockZ _ _ _ _ _ _ * _ = blockZ _ _ _ _ _ _
  rw [blockZ,blockZ,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases d : density i = q
  · rw [← d];simp only [↓reduceIte,(h k).reweight μ ν β i]
  · simp [d]

theorem moment_limit (hw : Budget w D) (hβ : 1 ≤ β) (a : ∀ k, Frame w t (R k))
    (μ : ℝ) (f : ℝ → ℝ) :
    Tendsto (fun k => average (ham k w t μ) (R k) β (fun i => f (density i)))
      atTop (𝓝 (moment w t β μ f)) := by
  have g : Tendsto (fun k => ∑ q ∈ charges X, blockZ w t μ β (R k) q * f q)
      atTop (𝓝 (∑ q ∈ charges X, canonZ w t μ β q * f q)) :=
    tendsto_finsetSum _ fun q _ => (canonZ_limit hw hβ a μ q).mul_const _
  simp only [block_sum] at g
  simp only [average,prob,div_mul_eq_mul_div,← Finset.sum_div,moment]
  exact g.div (partition_limit hw hβ a μ) (partition_pos hw t μ hβ).ne'

theorem meanCharge_eq {d C S : ℝ} (hw : Budget w D) (hβ : 1 ≤ β)
    (a : Gibbs w t β μ d C S) : meanCharge w t β μ = d := by
  choose R f using fun i => exists_frame i w t
  exact tendsto_nhds_unique (moment_limit hw hβ f μ id) (a.2 R f).2.1

theorem moment_le (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ)
    {f g : ℝ → ℝ} (a : ∀ q ∈ charges X, f q ≤ g q) :
    moment w t β μ f ≤ moment w t β μ g :=
  div_le_div_of_nonneg_right (sum_le_sum fun q h => mul_le_mul_of_nonneg_left
    (a q h) (canonZ_pos hw t μ hβ h).le) (partition_pos hw t μ hβ).le

end Heat
end HH

/- Sorting -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

variable {Y : Type} [Fintype Y]

theorem sorted (a : Y → ℝ) :
    ∃ e : Fin (Fintype.card Y) ≃ Y, ∀ i j, i ≤ j → a (e i) ≤ a (e j) := by
  let f (i : Y) := toLex (a i,Fintype.equivFin Y i)
  have l : Function.Injective f := by
    intro i j h
    exact (Fintype.equivFin Y).injective (congrArg (fun t => (ofLex t).2) h)
  let := LinearOrder.lift' f l
  let e := Fintype.orderIsoFinOfCardEq Y rfl
  refine ⟨e.toEquiv,?_⟩
  intro i j h
  have g : f (e i) ≤ f (e j) := e.monotone h
  exact (Prod.Lex.toLex_le_toLex.mp g).elim le_of_lt (fun z => z.1.le)

variable [Nonempty Y]

def slot (a : Y → ℝ) (i : ℕ) : Y :=
  (sorted a).choose (if h : i < Fintype.card Y then ⟨i,h⟩ else ⟨0,Fintype.card_pos⟩)

theorem slot_val (a : Y → ℝ) (i : Fin (Fintype.card Y)) :
    slot a i.val = (sorted a).choose i := by simp [slot,i.isLt]

theorem slot_le (a : Y → ℝ) {i j : ℕ} (h : i ≤ j) (v : j < Fintype.card Y) :
    a (slot a i) ≤ a (slot a j) := by
  rw [slot,slot,dite_eq_left (h.trans_lt v),dite_eq_left v]
  exact (sorted a).choose_spec _ _ h

theorem slot_inj (a : Y → ℝ) {i j : ℕ} (hi : i < Fintype.card Y) (hj : j < Fintype.card Y)
    (h : slot a i = slot a j) : i = j := by
  rw [slot,slot,dite_eq_left hi,dite_eq_left hj] at h
  exact congrArg Fin.val ((sorted a).choose.injective h)

theorem slot_sum (a f : Y → ℝ) :
    (∑ i ∈ range (Fintype.card Y), f (slot a i)) = ∑ j, f j := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (slot a i))]
  exact Fintype.sum_equiv (sorted a).choose _ _ (fun i => by rw [slot_val])

theorem slot_prefix (a f : Y → ℝ) {n : ℕ} (v : n ≤ Fintype.card Y) :
    (∑ j, f j) = (∑ i ∈ range n, f (slot a i)) +
      ∑ i ∈ Ico n (Fintype.card Y), f (slot a i) := by
  rw [sum_range_add_sum_Ico _ v,slot_sum]

end Spectrum
end HH

/- RankBounds -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

variable {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ} {a f : Y → ℝ} {b : ℝ}

theorem ordinal_bound (lo : ∀ i, 0 ≤ a i + b) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (v : n < Fintype.card Y) (h : (n:ℝ)+1 ≤ ∑ i, f i) :
    a (slot a n) + b ≤ ∑ i, (a i+b)*f i := by
  rw [slot_prefix a f v.le] at h
  have j : 1 ≤ ∑ i ∈ Ico n (Fintype.card Y), f (slot a i) := by
    have l := sum_le_sum (s:=range n) (fun i _ => (hf (slot a i)).2)
    simp at l
    linarith
  rw [slot_prefix a _ v.le]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => mul_nonneg (lo _) (hf _).1)
    ((le_mul_of_one_le_right (lo _) j).trans ?_)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hf _).1
  exact add_le_add_left (slot_le a (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) _

theorem count_decay (a : Y → ℝ) {γ : ℝ} (k : 0 ≤ γ) (v : n < Fintype.card Y) :
    ((n:ℝ)+1) * exp (-γ*a (slot a n)) ≤ ∑ i, exp (-γ*a i) := by
  rw [slot_prefix a _ v]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => (exp_pos _).le)
  have j := sum_le_sum (s:=range (n+1)) (f:=fun _ => exp (-γ*a (slot a n)))
    (g:=fun i => exp (-γ*a (slot a i))) fun i hi =>
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (slot_le _ (Nat.le_of_lt_succ (mem_range.mp hi)) v) (neg_nonpos.mpr k))
  simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] using j

theorem count_weight (a : Y → ℝ) (v : n < Fintype.card Y) :
    ((n:ℝ)+1) * exp (-a (slot a n)) ≤ ∑ i, exp (-a i) := by
  simpa only [neg_mul,one_mul] using count_decay a (zero_le_one' ℝ) v

omit [Nonempty Y] in
theorem orthogonal_columns [DecidableEq Y] {A U : Op Y} (h : Resolves A U) (u : Aᵀ = A)
    (b : ℝ) (j : Y) :
    ∑ i, (ev (U i) A + b)*(U i j)^2 = A j j + b := by
  have t := h.expect u (Pi.single j 1)
  have d (i) : U i ⬝ᵥ Pi.single j 1 = U i j := by simp [dotProduct,Pi.single_apply]
  simp only [d,ev_basis] at t
  simp only [add_mul,sum_add_distrib,← Finset.mul_sum,t]
  have v : ∑ i, (U i j)^2 = 1 := h.1.T.mass_eq j
  rw [v,mul_one]

end Spectrum
end HH
