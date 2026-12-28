module

public import Holstein.Fock05

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- ThermalOps -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}
variable {v : Vec (Basis X K)} {d : ℝ}

omit [Nonempty X] in
theorem extend_full (h : mass v = 1) : Full (extendWave v) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop K] with L o
  rw [pad_part o,spread_mass (grow_inj o),h]

omit [Nonempty X] in
theorem extend_sector (h : Sector v d) : InSector (extendWave v) d := by
  intro L i a
  by_cases q : number i ∈ Set.range (number (X:=X) (K:=K))
  · obtain ⟨s,g⟩ := q
    have u : v s ≠ 0 := by
      unfold part extendWave at a
      rwa [← g,spread_on number_inj] at a
    have e : ∀ x, (i x).1 = (s x).1 := fun x => congrArg Prod.fst (congrFun g.symm x)
    unfold density sublattice charge
    simp only [e]
    exact h s u
  exact False.elim (a (spread_off v q))

omit [Nonempty X] in
theorem compatible_diag (f : ∀ k, Basis X k → ℝ) (a : ∀ k s, |f k s| ≤ 1)
    (b : ∀ i j (h : i ≤ j) s, f j (grow h s) = f i s) :
    Compatible (fun k => diagonal (f k)) (fun k v => mean v (f k)) := by
  have e (i j) (h : i ≤ j) (v : Vec (Basis X i)) :
      ev (part j (extendWave v)) (diagonal (f j)) = ev v (diagonal (f i)) := by
    rw [pad_part h]
    refine spread_ev (grow_inj h) ?_ v
    intro s u
    simp [diagonal_apply,(grow_inj h).eq_iff,b]
  refine ⟨fun k => Bnd.diag zero_le_one (a k),fun i j h v _ => (e i j h v).ge,?_⟩
  intro i v _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i] with j h
  rw [e i j h,mean_diag]

def pairMatrix (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :=
  (annihilate X K)ᵀ * annihilate X K

omit [Nonempty X] in
theorem pair_ev (v : Vec (Basis X K)) : ev v (pairMatrix X K) = SC v := by
  rw [pairMatrix,ev_mul,transpose_transpose,← mass_dot,SC_mass]

theorem compatible_pair (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    Compatible (pairMatrix X) (fun _ v => pairOrder (extendWave v)) := by
  refine ⟨fun k => ?_,?_,?_⟩
  · simpa only [pairMatrix,mul_one] using ((annihilate_bound X k).T.mul (annihilate_bound X k))
  · intro i j h v _
    rw [pair_ev,pair_ev,pad_part h,SC_mass,SC_mass]
    refine le_trans ?_ (restrict_mass (grow_inj h) _)
    rw [spread_mul (grow_inj h) (same_annihilate h)]
  · intro i v hv
    simp only [pair_ev]
    exact sc_limit (extend_full hv)

omit [Nonempty X] in
theorem density_mean (a : Frame w t U) (i : Basis X K) : mean (U i) density = density i := by
  rw [← mean_const (a.norm i) (density i),mean,mean]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : U i j = 0
  · simp [h]
  · rw [a.2 i j h]

theorem compatible_density (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    Compatible (fun k => diagonal (density (X:=X) (K:=k))) (fun _ v => mean v density) :=
  compatible_diag (fun _ => density) (fun _ => density_box) (fun _ _ _ _ => rfl)

theorem compatible_charge (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    Compatible (fun k => diagonal (fun s : Basis X k => stagger s ^ 2)) (fun _ v => CDW v) :=
  compatible_diag (fun _ s => stagger s ^ 2) (fun k s => by
    simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (stagger_box s) 2)
    (fun _ _ _ _ => rfl)

end Heat
end HH

/- Gibbs -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}
variable {d C S : ℝ}

theorem gibbs (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    ∃ d C S, Gibbs w t β μ d C S := by
  obtain ⟨d,a⟩ := observed hw hβ (t:=t) μ (compatible_density X)
  obtain ⟨C,b⟩ := observed hw hβ (t:=t) μ (compatible_charge X)
  obtain ⟨S,c⟩ := observed hw hβ (t:=t) μ (compatible_pair X)
  refine ⟨d,C,S,partition_pos hw t μ hβ,fun R h =>
    ⟨partition_limit hw hβ h μ,?_,(b R h).1,?_⟩⟩
  · simpa only [density_mean (h _)] using (a R h).1
  · simpa only [pair_ev] using (c R h).2

theorem Gibbs.unique {d' C' S' : ℝ} (a : Gibbs w t β μ d C S) (b : Gibbs w t β μ d' C' S') :
    d = d' ∧ C = C' ∧ S = S' := by
  choose R h using fun i => exists_frame i w t
  obtain ⟨_,p,q,r⟩ := a.2 R h
  obtain ⟨_,p',q',r'⟩ := b.2 R h
  exact ⟨tendsto_nhds_unique p p',tendsto_nhds_unique q q',tendsto_nhds_unique r r'⟩

theorem Gibbs.bare (g : Gibbs w t β μ d C S) (hw : Budget w D) (hβ : 1 ≤ β)
    (h : ∀ k, Frame w t (R k)) :
    Tendsto (fun k => average (ham k w t μ) (R k) β
      (fun i => pairOrder (extendWave (R k i)))) atTop (𝓝 S) := by
  obtain ⟨v,p⟩ := observed hw hβ (t:=t) μ (compatible_pair X)
  have e := (p R h).2
  simp only [pair_ev] at e
  rw [tendsto_nhds_unique (g.2 R h).2.2.2 e]
  exact (p R h).1

end Heat
end HH

/- HeatField -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}
variable {d C S q C' S' : ℝ}

theorem Frame.reweight (h : Frame w t U) (μ ν β : ℝ) (i : Basis X K) :
    weight (ham K w t ν) U β i = weight (ham K w t μ) U β i *
      exp (β*vol X*(ν-μ)*density i) := by
  rw [weight,weight,← exp_add,h.field i μ ν]
  congr 1;ring

theorem Frame.tilt (h : Frame w t U) (μ ν β : ℝ) :
    Z (ham K w t μ) U β *
      exp (β*vol X*(ν-μ)*average (ham K w t μ) U β density) ≤ Z (ham K w t ν) U β := by
  let A := ham K w t μ
  have e : ∑ i, prob A U β i * (β*vol X*(ν-μ)*density i) =
      β*vol X*(ν-μ)*average A U β density := by
    rw [average,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm .. |>.symm
  refine (mul_le_mul_of_nonneg_left (jensen_exp (fun i => (prob_pos A U β i).le)
    (prob_sum A U β) _ e) (Z_pos ..).le).trans_eq ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h.reweight μ ν β i,← mul_assoc,prob,mul_div_cancel₀ _ (Z_pos ..).ne']

theorem Gibbs.support (g : Gibbs w t β μ d C S) (hw : Budget w D) (hβ : 1 ≤ β) :
    Supports (free w t β) μ d 0 := by
  choose R a using fun i => exists_frame i w t
  intro ν
  obtain ⟨z,m,_⟩ := g.2 R a
  have b : 0 < β := by linarith
  have x : partition w t μ β * exp (β*vol X*(ν-μ)*d) ≤ partition w t ν β :=
    le_of_tendsto_of_tendsto (z.mul ((Real.continuous_exp.tendsto _).comp
      (m.const_mul (β*vol X*(ν-μ))))) (partition_limit hw hβ a ν)
        (Eventually.of_forall fun i => (a i).tilt μ ν β)
  have y := Real.log_le_log (mul_pos g.1 (exp_pos _)) x
  rw [Real.log_mul g.1.ne' (exp_pos _).ne',Real.log_exp] at y
  have p := mul_pos b (vol_pos X)
  rw [free,free,add_zero,le_div_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  linarith only [y]

theorem Gibbs.bounds (g : Gibbs w t β μ d C S) : |d| ≤ 1 := by
  choose R a using fun i => exists_frame i w t
  apply le_of_tendsto (g.2 R a).2.1.abs
  apply Eventually.of_forall
  intro i
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (prob_sum (ham i w t μ) (R i) β).le)
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_pos (prob_pos ..)]
  exact mul_le_of_le_one_right (prob_pos ..).le (density_box j)

theorem free_lip (hw : Budget w D) (hβ : 1 ≤ β) (t : ℝ) :
    LipschitzOne (free w t β) := by
  have a (x y : ℝ) : free w t β x - free w t β y ≤ |y-x| := by
    obtain ⟨d,C,S,g⟩ := gibbs hw hβ t x
    have p : |(y-x)*d| ≤ |y-x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) g.bounds
    linarith only [g.support hw hβ y,(abs_le.mp p).1]
  intro x y
  exact abs_le.mpr ⟨by linarith [a x y],by rw [abs_sub_comm];exact a y x⟩

theorem free_exp (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    exp (β*vol X*free w t β μ) = partition w t μ β := by
  rw [free,mul_div_cancel₀ _ (mul_pos (by linarith : 0 < β) (vol_pos X)).ne',
    Real.exp_log (partition_pos hw t μ hβ)]

end Heat
end HH

/- BlockZ -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

omit [Nonempty X] in
theorem charge_mem (i : Basis X K) : density i ∈ charges X :=
  mem_image.mpr ⟨fun x => ((i x).1,0),mem_univ _,rfl⟩

theorem charge_bound {q : ℝ} (h : q ∈ charges X) : |q| ≤ 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact density_box i

theorem ends (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    (-1:ℝ) ∈ charges X ∧ (1:ℝ) ∈ charges X := by
  constructor
  · simpa [density,sublattice,vac,charge,sign,avg_const] using
      charge_mem (X:=X) (K:=0) (fun _ => vac false)
  · simpa [density,sublattice,vac,charge,sign,avg_const] using
      charge_mem (X:=X) (K:=0) (fun _ => vac true)

omit [Nonempty X] in
theorem sector_ortho (a : Frame w t U) (b : Frame w t V) (k : K ≤ L)
    (i : Basis X K) (j : Basis X L) (h : density i ≠ density j) :
    V j ⬝ᵥ spread (grow k) (U i) = 0 := by
  rw [dotProduct_comm,spread_dot (grow_inj k),dotProduct]
  apply sum_eq_zero
  intro s _
  rw [Function.comp_apply]
  by_cases x : U i s = 0
  · simp [x]
  by_cases y : V j (grow k s) = 0
  · simp [y]
  exact (h ((a.2 i s x).symm.trans (b.2 j _ y))).elim

theorem block_mono (a : Frame w t U) (b : Frame w t V) (k : K ≤ L) (μ β q : ℝ) :
    blockZ w t μ β U q ≤ blockZ w t μ β V q := by
  let A := ham K w t μ
  let B := ham L w t μ
  let M (j : Basis X L) := if density j = q then weight B V β j else 0
  have nn (j : Basis X L) : 0 ≤ M j := by unfold M;split;exact (weight_pos ..).le;exact le_rfl
  have e (i : Basis X K) : (if density i = q then weight A U β i else 0) ≤
      ∑ j, (V j ⬝ᵥ spread (grow k) (U i))^2 * M j := by
    split_ifs with h
    · have c := exp_expect (ham_sym ..) (b.eigen μ)
        ((spread_mass (grow_inj k) (U i)).trans (a.norm i)) β
      rw [spread_ev (grow_inj k) (same_ham k w t μ)] at c
      refine c.trans_eq (sum_congr rfl fun j _ => ?_)
      unfold M
      by_cases y : density j = q
      · rw [ite_eq_left y]
      · rw [sector_ortho a b k i j (fun g => y (g.symm.trans h))];simp
    · exact sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (nn j)
  refine (sum_le_sum (s:=univ) fun i _ => e i).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  apply mul_le_of_le_one_left (nn j)
  simp_rw [dotProduct_comm (V j),spread_dot (grow_inj k)]
  rw [a.1.1.parseval]
  exact (restrict_mass (grow_inj k) _).trans_eq (b.norm j)

omit [Nonempty X] in
theorem block_le (w : Edge X → ℝ) (t μ β : ℝ) (U : Op (Basis X K)) (q : ℝ) :
    blockZ w t μ β U q ≤ Z (ham K w t μ) U β := by
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact (weight_pos ..).le

omit [Nonempty X] in
theorem le_canonZ (hw : Budget w D) (hβ : 1 ≤ β)
    (h : Frame w t U) (μ q : ℝ) : blockZ w t μ β U q ≤ canonZ w t μ β q := by
  unfold canonZ
  refine le_csSup ?_ ⟨K,U,h,rfl⟩
  refine ⟨partition w t μ β,?_⟩
  rintro _ ⟨L,V,k,rfl⟩
  exact (block_le ..).trans (le_partition hw hβ k μ)

theorem canonZ_pos (hw : Budget w D) (t μ : ℝ) (hβ : 1 ≤ β)
    {q : ℝ} (h : q ∈ charges X) : 0 < canonZ w t μ β q := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨U,g⟩ := exists_frame 0 w t
  refine lt_of_lt_of_le ?_ (le_canonZ hw hβ g μ _)
  unfold blockZ
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,?_⟩
  · split
    · exact (weight_pos ..).le
    · exact le_rfl
  · simpa only [↓reduceIte] using weight_pos (ham 0 w t μ) U β i

theorem canonZ_limit (hw : Budget w D) (hβ : 1 ≤ β)
    (a : ∀ k, Frame w t (R k)) (μ q : ℝ) :
    Tendsto (fun K => blockZ w t μ β (R K) q) atTop (𝓝 (canonZ w t μ β q)) := by
  have b : BddAbove (Set.range fun K => blockZ w t μ β (R K) q) :=
    ⟨_,Set.forall_mem_range.mpr fun K => le_canonZ hw hβ (a K) μ q⟩
  have g : Monotone fun K => blockZ w t μ β (R K) q :=
    fun i j h => block_mono (a i) (a j) h μ β q
  have e : canonZ w t μ β q = ⨆ K, blockZ w t μ β (R K) q := by
    refine le_antisymm ?_ (ciSup_le fun i => le_canonZ hw hβ (a i) μ q)
    refine csSup_le ⟨_,0,R 0,a 0,rfl⟩ ?_
    rintro _ ⟨j,V,k,rfl⟩
    exact (block_mono k (a j) le_rfl μ β q).trans (le_ciSup b j)
  rw [e]
  exact tendsto_atTop_ciSup g b

end Heat
end HH

/- FixedMinimum -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Fixed

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K L : ℕ}
    {w : Edge X → ℝ} {t μ D d ε r : ℝ} {A : Op (Basis X K)}
    {u v : Vec (Basis X K)}

variable {ψ : Wave X} {E : ℝ} {ν : ℝ}

theorem field_energy (hs : Sector u d) (hu : mass u = 1)
    (w : Edge X → ℝ) (t μ ν : ℝ) :
    ev u (ham K w t ν) = ev u (ham K w t μ) - (ν-μ)*(vol X*d) := by
  simp only [ham,ev_sub,ev_smul,sector_total hu hs,vol]
  ring

theorem canonical_of_lower (a : Full ψ) (b : InSector ψ d)
    (h : Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 E))
    (l : ∀ (K : ℕ) (u : Vec (Basis X K)), mass u = 1 → Sector u d → E ≤ ev u (ham K w t μ)) :
    Canonical w t d ψ := by
  refine ⟨a,b,fun ν => ⟨_,move_charge a b h ν,?_⟩⟩
  intro K u j p
  rw [field_energy p j w t μ ν]
  exact sub_le_sub (l K u j p) le_rfl

omit [Nonempty X] [DecidableEq X] in
theorem sector_pad (h : K ≤ L) (p : Sector u d) : Sector (spread (grow h) u) d := by
  intro i hi
  obtain ⟨j,rfl⟩ := not_not.mp (mt (spread_off (e:=grow h) u) hi)
  rw [spread_on (grow_inj h)] at hi
  exact p _ hi

end Fixed
end HH

/- Conditional -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Fixed
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

variable {F : ∀ k, Op (Basis X k)} {G : ∀ k, Vec (Basis X k) → ℝ} {d q : ℝ}

def keep {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (A : Op (Basis X K)) (d : ℝ) :=
  A * diagonal (fun i => if density i = d then (1:ℝ) else 0)

omit [Nonempty X] in
theorem keep_ev {v : Vec (Basis X K)} (A : Op (Basis X K)) (d : ℝ)
    (g : Sector v q) : ev v (keep A d) = if q = d then ev v A else 0 := by
  have k : diagonal (fun i => if density i = d then (1:ℝ) else 0) *ᵥ v =
      if q = d then v else 0 := by
    funext i
    rw [mulVec_diagonal]
    by_cases y : v i = 0
    · split_ifs <;> simp [y]
    rw [g i y];split <;> simp
  rw [keep,ev,← mulVec_mulVec,k]
  split <;> simp [ev]

omit [Nonempty X] in
theorem sector_mean {v : Vec (Basis X K)} (m : mass v = 1) (g : Sector v q) :
    mean v density = q := by
  rw [← mean_const m q,mean,mean]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : v j = 0
  · simp [h]
  · rw [g j h]

omit [Nonempty X] in
theorem keep_test (a : Compatible F G) (d : ℝ) :
    SectorTest (fun i => keep (F i) d)
      (fun i v => if mean v density = d then G i v else 0) := by
  constructor
  · intro i
    have p : Bnd (diagonal (fun s : Basis X i => if density s = d then (1:ℝ) else 0)) 1 :=
      Bnd.diag zero_le_one fun _ => by split <;> simp
    simpa only [keep,mul_one] using (a.bnd i).mul p
  · intro i j h v m q g
    rw [keep_ev _ _ g,keep_ev _ _ (extend_sector g _)]
    split
    · exact a.mono i j h v m
    · exact le_rfl
  · intro i v m q g
    simp only [keep_ev _ _ (extend_sector g _),sector_mean m g]
    by_cases h : q = d
    · simp only [h,↓reduceIte];exact a.lim i v m
    · simp only [h,↓reduceIte];exact tendsto_const_nhds

omit [Nonempty X] in
theorem conditioned_eq (w : Edge X → ℝ) (t μ β d : ℝ) (U : Op (Basis X K))
    (f : Basis X K → ℝ) :
    conditioned w t μ β d U f =
    average (ham K w t μ) U β (fun i => if density i = d then f i else 0) *
      Z (ham K w t μ) U β / blockZ w t μ β U d := by
  simp only [conditioned,average,Heat.prob,div_mul_eq_mul_div,← Finset.sum_div,
    div_mul_cancel₀ _ (Z_pos ..).ne']
  simp only [ite_mul,mul_ite,zero_mul,mul_zero]

theorem restricted_limit (hw : Budget w D) (hβ : 1 ≤ β) (hd : d ∈ charges X)
    (t μ : ℝ) (a : Compatible F G) :
    ∃ x : ℝ, ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) →
      Tendsto (fun k => conditioned w t μ β d (R k) (fun i => G k (R k i))) atTop (𝓝 x) ∧
      Tendsto (fun k => conditioned w t μ β d (R k) (fun i => ev (R k i) (F k))) atTop (𝓝 x) := by
  obtain ⟨x,p⟩ := observed_sector (t:=t) hw hβ μ (keep_test a d)
  refine ⟨x*partition w t μ β/canonZ w t μ β d,?_⟩
  intro R g
  obtain ⟨l,r⟩ := p R g
  simp only [density_mean (g _),keep_ev _ _ ((g _).2 _)] at l r
  simp only [conditioned_eq]
  have c := partition_limit hw hβ g μ
  have j := canonZ_limit hw hβ g μ d
  have y := (canonZ_pos hw t μ hβ hd).ne'
  exact ⟨(l.mul c).div j y,(r.mul c).div j y⟩

theorem conditioned_shift (h : Frame w t U) (μ ν β d : ℝ) (f : Basis X K → ℝ) :
    conditioned w t ν β d U f = conditioned w t μ β d U f := by
  let B := β*vol X*(ν-μ)
  have e (i : Basis X K) :
      (if density i = d then Heat.weight (ham K w t ν) U β i else 0) =
      (if density i = d then Heat.weight (ham K w t μ) U β i else 0)*exp (B*d) := by
    by_cases a : density i = d
    · simp only [a,↓reduceIte,h.reweight μ ν β i];rfl
    · simp [a]
  simp only [conditioned,blockZ,e,mul_right_comm _ (exp (B*d)),← Finset.sum_mul]
  exact mul_div_mul_right _ _ (exp_pos _).ne'

end Fixed
end HH

/- CanonicalGibbs -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Fixed
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

variable {d C S C' S' : ℝ} {u : Vec (Basis X K)}

theorem canonical_gibbs (hw : Budget w D) (hβ : 1 ≤ β) (hd : d ∈ charges X) (t : ℝ) :
    ∃ C S, CanonicalGibbs w t β d C S := by
  obtain ⟨C,c⟩ := restricted_limit hw hβ hd t 0 (compatible_charge X)
  obtain ⟨S,p⟩ := restricted_limit hw hβ hd t 0 (compatible_pair X)
  refine ⟨C,S,fun μ => ⟨canonZ_pos hw t μ hβ hd,fun R h => ⟨canonZ_limit hw hβ h μ d,?_⟩⟩⟩
  simp only [conditioned_shift (h _) 0 μ β d]
  exact ⟨(c R h).1,(p R h).1,by simpa only [pair_ev] using (p R h).2⟩

theorem CanonicalGibbs.unique (a : CanonicalGibbs w t β d C S)
    (b : CanonicalGibbs w t β d C' S') : C = C' ∧ S = S' := by
  choose R h using fun k => exists_frame k w t
  obtain ⟨_,c,l,_⟩ := (a 0).2 R h
  obtain ⟨_,c',l',_⟩ := (b 0).2 R h
  exact ⟨tendsto_nhds_unique c c',tendsto_nhds_unique l l'⟩

theorem block_lower (a : Frame w t U) (h : mass u = 1) (g : Sector u d) (μ β : ℝ) :
    exp (-β * ev u (ham K w t μ)) ≤ blockZ w t μ β U d := by
  refine (exp_expect (ham_sym ..) (a.eigen μ) h β).trans (sum_le_sum fun i _ => ?_)
  by_cases e : density i = d
  · rw [ite_eq_left e]
    have k := cs (U i) u
    rw [len_one (a.norm i),len_one h,mul_one] at k
    exact mul_le_of_le_one_left (weight_pos ..).le (by
      nlinarith only [(abs_le.mp k).1,(abs_le.mp k).2])
  have k : U i ⬝ᵥ u = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases z : u j = 0
    · rw [z,mul_zero]
    exact mul_eq_zero_of_left (not_ne_iff.mp fun x =>
      e ((a.2 i j x).symm.trans (g j z))) _
  simp only [k,e,↓reduceIte,zero_pow (by norm_num : 2 ≠ 0),zero_mul,le_refl]

end Fixed
end HH

/- HeatLip -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}
variable {d C S q C' S' : ℝ}

theorem Frame.change (a : Frame w t U) (μ ν : ℝ) (hβ : 1 ≤ β) (i : Basis X K) :
    weight (ham K w t ν) U β i ≤ weight (ham K w t μ) U β i * exp (β*vol X*|ν-μ|) := by
  rw [a.reweight μ ν β i]
  apply mul_le_mul_of_nonneg_left _ (weight_pos ..).le
  apply Real.exp_le_exp.mpr
  rw [mul_assoc (β*vol X)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (vol_pos X).le)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (density_box i)

theorem Frame.prob_ratio (a : Frame w t U) (μ ν : ℝ) (hβ : 1 ≤ β) (i : Basis X K) :
    prob (ham K w t ν) U β i ≤ prob (ham K w t μ) U β i * exp (2*(β*vol X*|ν-μ|)) := by
  have r : Z (ham K w t μ) U β ≤ Z (ham K w t ν) U β * exp (β*vol X*|ν-μ|) := by
    rw [abs_sub_comm,Z,Z,Finset.sum_mul]
    exact sum_le_sum fun j _ => a.change ν μ hβ j
  rw [prob,prob,div_mul_eq_mul_div,div_le_div_iff₀ (Z_pos ..) (Z_pos ..),two_mul,exp_add]
  refine (mul_le_mul (a.change μ ν hβ i) r (Z_pos ..).le
    (mul_nonneg (weight_pos ..).le (exp_pos _).le)).trans_eq ?_
  ring

theorem density_shift (a : Frame w t U) (μ ν : ℝ) (hβ : 1 ≤ β) :
    average (ham K w t ν) U β density+1 ≤
      (average (ham K w t μ) U β density+1) * exp (2*(β*vol X*|ν-μ|)) := by
  have e (x : ℝ) : average (ham K w t x) U β density+1 =
      ∑ i, prob (ham K w t x) U β i * (density i+1) := by
    simp only [average,mul_add,mul_one,sum_add_distrib,prob_sum]
  rw [e,e,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_right_comm (prob (ham K w t μ) ..)]
  exact mul_le_mul_of_nonneg_right (a.prob_ratio μ ν hβ i)
    (by linarith only [(abs_le.mp (density_box i)).1])

theorem Gibbs.upper (a : Gibbs w t β μ d C S) (b : Gibbs w t β ν q C' S') (hβ : 1 ≤ β) :
    q+1 ≤ (d+1) * exp (2*(β*vol X*|ν-μ|)) := by
  choose R h using fun k => exists_frame k w t
  exact le_of_tendsto_of_tendsto ((b.2 R h).2.1.add_const 1)
    (((a.2 R h).2.1.add_const 1).mul_const _) (Eventually.of_forall fun i =>
      density_shift (h i) μ ν hβ)

theorem continuous_density {d C S : ℝ → ℝ} (a : ∀ x, Gibbs w t β x (d x) (C x) (S x))
    (hβ : 1 ≤ β) : Continuous d := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have p : Tendsto (fun y => exp (2*(β*vol X*|y-x|))) (𝓝 x) (𝓝 1) := by
    have c : Continuous (fun y => exp (2*(β*vol X*|y-x|))) := by fun_prop
    simpa only [sub_self,abs_zero,mul_zero,exp_zero] using c.tendsto x
  have l : Tendsto (fun y => (d x+1) / exp (2*(β*vol X*|y-x|))-1) (𝓝 x) (𝓝 (d x)) := by
    simpa using ((tendsto_const_nhds (x:=d x+1)).div p one_ne_zero).sub_const 1
  have u : Tendsto (fun y => (d x+1) * exp (2*(β*vol X*|y-x|))-1) (𝓝 x) (𝓝 (d x)) := by
    simpa using (p.const_mul (d x+1)).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun y => ?_) (fun y => ?_)
  · rw [sub_le_iff_le_add,div_le_iff₀ (exp_pos _),abs_sub_comm y]
    exact (a y).upper (a x) hβ
  · exact le_sub_iff_add_le.mpr ((a x).upper (a y) hβ)

end Heat
end HH

/- Swap -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

open Mirror

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {t β μ D : ℝ} {U : Op (Basis X K)}

def reflectState (u : Vec (Basis X K)) := toFull (toTwin u ∘ Prod.swap)

theorem twin_dot (u v : Vec (Basis X K)) : toTwin u ⬝ᵥ toTwin v = u ⬝ᵥ v := by
  rw [dotProduct,dotProduct,← Equiv.sum_comp (sew X K) (fun s => u s * v s)]
  refine sum_congr rfl fun i _ => ?_
  simp only [toTwin,mul_mul_mul_comm (normSign i) (u _),← sq,normSign_sq,one_mul]

theorem reflected_ortho (a : Ortho U) : Ortho (of fun i => reflectState (U i)) := by
  intro i j
  change reflectState (U i) ⬝ᵥ reflectState (U j) = _
  rw [← twin_dot,reflectState,reflectState,twins_back,twins_back,← a i j,← twin_dot (U i)]
  exact (Equiv.prodComm _ _).sum_comp (fun x => toTwin (U i) x * toTwin (U j) x)

theorem swap_Q (u : Vec (Twins X K)) :
    mean (u ∘ Prod.swap) (fun x => Q x.1-Q x.2) = -mean u (fun x => Q x.1-Q x.2) := by
  have e := (Equiv.prodComm _ _).sum_comp (fun x => (Q x.1-Q x.2) * u x ^ 2)
  rw [mean,mean,← e,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  change _ = -((Q i.2-Q i.1) * u i.swap ^ 2)
  rw [← neg_mul,neg_sub]; rfl

theorem kinetic_flip (g : ∀ i j, w (i,j) = w (j,i)) (x y : Twins X K) :
    mirrored (kinetic K w) x.swap y.swap = mirrored (kinetic K w) x y := by
  simp only [mirrored_kinetic,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [g j i,mirrored_edge,mirrored_edge]
  simp only [tensor,of_apply,Matrix.sum_apply,Matrix.add_apply,Prod.fst_swap,Prod.snd_swap,mul_comm]

theorem kinetic_exchange (g : ∀ i j, w (i,j) = w (j,i)) (u : Vec (Twins X K)) :
    ev (u ∘ Prod.swap) (mirrored (kinetic K w)) = ev u (mirrored (kinetic K w)) := by
  let E := Equiv.prodComm (Half X K) (Half X K)
  let A := mirrored (kinetic K w)
  change ev (u ∘ Prod.swap) A = ev u A
  rw [ev,ev,dotProduct,dotProduct,← E.sum_comp (fun x => u x * (A *ᵥ u) x)]
  refine sum_congr rfl fun i _ => congrArg (fun a => u i.swap * a) ?_
  rw [mulVec,mulVec,dotProduct,dotProduct,← E.sum_comp (fun x => A (E i) x * u x)]
  exact sum_congr rfl fun j _ => congrArg (· * u j.swap) (kinetic_flip g i j).symm

theorem reflected_energy (g : ∀ i j, w (i,j) = w (j,i)) (t μ : ℝ) (u : Vec (Basis X K)) :
    ev (reflectState u) (ham K w t (-μ)) = ev u (ham K w t μ) := by
  let C : Op (Half X K) := of fun i j => toTwin u (i,j)
  have b : ev (flatten Cᵀ) (mirrored (kinetic K w)) = ev (flatten C) (mirrored (kinetic K w)) :=
    kinetic_exchange g (flatten C)
  have h (v : Vec (Basis X K)) (ν : ℝ) : ev v (ham K w t ν) =
      ev v (ham K w t 0) - ν*mean (toTwin v) (fun x => Q x.1-Q x.2) := by
    have e := twin_mean v total
    simp only [twin_total] at e
    simp only [e,ham,ev_sub,ev_smul,zero_smul,sub_zero,mean_diag]
  rw [h,h u,energy_mirror,energy_mirror,reflectState,twins_back,swap_Q]
  have e : toTwin u ∘ Prod.swap = flatten Cᵀ := rfl
  rw [e,show toTwin u = flatten C from rfl,b,flatten_mean,flatten_mean,transpose_transpose]
  ring

variable [Nonempty X]

theorem even_Z (g : ∀ i j, w (i,j) = w (j,i)) (h : Frame w t U) (β μ : ℝ) :
    Z (ham K w t μ) U β = Z (ham K w t (-μ)) U β := by
  have l (x : ℝ) : Z (ham K w t x) U β ≤ Z (ham K w t (-x)) U β := by
    have y := mono_Z (A:=ham K w t (-x)) (ham_sym ..) (h.eigen (-x)) (reflected_ortho h.1.1)
      id Function.injective_id (fun _ _ => rfl) β
    refine le_trans (le_of_eq ?_) y
    exact sum_congr rfl fun i _ => congrArg (fun E => exp (-β*E))
      (reflected_energy g t x (U i)).symm
  exact le_antisymm (l μ) (by simpa only [neg_neg] using l (-μ))

theorem free_even (hw : Budget w D) (g : ∀ i j, w (i,j) = w (j,i)) (hβ : 1 ≤ β) (t μ : ℝ) :
    free w t β μ = free w t β (-μ) := by
  choose R a using fun k => exists_frame k w t
  have e := tendsto_nhds_unique
    ((partition_limit hw hβ a μ).congr' (Eventually.of_forall fun k => even_Z g (a k) β μ))
    (partition_limit hw hβ a (-μ))
  rw [free,free,e]

theorem thermal_half (hw : Budget w D) (g : ∀ i j, w (i,j) = w (j,i)) (hβ : 1 ≤ β)
    {d C S : ℝ → ℝ} (a : ∀ x, Gibbs w t β x (d x) (C x) (S x)) : d 0 = 0 := by
  have p (x : ℝ) : 0 ≤ x*d x := by
    have q := (a x).support hw hβ (-x)
    rw [← free_even hw g hβ t x] at q
    linarith only [q]
  have y := (continuous_density a hβ).tendsto 0
  apply le_antisymm
  · apply le_of_tendsto (y.mono_left (nhdsWithin_le_nhds (s:=Set.Iio 0)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonpos_of_mul_nonneg_right (p x) hx
  · apply ge_of_tendsto (y.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonneg_of_mul_nonneg_right (p x) hx

end Heat
end HH
