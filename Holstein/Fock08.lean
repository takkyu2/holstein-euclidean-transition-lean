module

public import Holstein.Fock07

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- Modes -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K L M : ℕ} {w : Edge X → ℝ} {D t μ β d E : ℝ}
    {U : Op (Basis X K)} {R : ∀ k, Op (Basis X k)}
    {ψ : Wave X} {φ : ℕ → ℕ}

def index (w : Edge X → ℝ) (t : ℝ) (U : Op (Basis X K)) :=
  slot (fun i => ev (U i) (ham K w t 0))

def mode (w : Edge X → ℝ) (t : ℝ) (U : Op (Basis X K)) (i : ℕ) :=
  U (index w t U i)

def level (w : Edge X → ℝ) (t : ℝ) (U : Op (Basis X K)) (i : ℕ) :=
  ev (mode w t U i) (ham K w t 0)

theorem room (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (K : ℕ) :
    K < Fintype.card (Basis X K) := by
  let f (i : Fin (K+1)) : Basis X K := fun _ => ((false,false),i)
  have h : Function.Injective f := by
    intro i j e
    exact congrArg (fun s : Basis X K => (s (Classical.arbitrary (Site X))).2) e
  apply Nat.lt_of_succ_le
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ h

omit [Nonempty X] in
theorem level_floor (hw : Budget w D) (h : Frame w t U) (i : Basis X K) :
    0 ≤ ev (U i) (ham K w t 0) + allowance X D t 0 := by
  linarith only [(abs_le.mp (atom_control hw (h.norm i) t 0)).2,cost_nonneg (U i)]

def ceiling (w : Edge X → ℝ) (D t : ℝ) (i : ℕ) :=
  ∑ s : Basis X i, (ham i w t 0 s s + allowance X D t 0)

theorem level_cap (hw : Budget w D) (h : Frame w t U) {i : ℕ} (x : i ≤ K) :
    level w t U i + allowance X D t 0 ≤ ceiling w D t i := by
  let f (j) := mass (U j ∘ grow x)
  have y (j) : f j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mass_nonneg _,(restrict_mass (grow_inj x) _).trans_eq (h.norm _)⟩
  have e : (i:ℝ)+1 ≤ ∑ j, f j := by
    have a (s : Basis X i) : ∑ j, (U j (grow x s))^2 = 1 := h.1.1.T.mass_eq _
    unfold f mass
    rw [sum_comm]
    simp only [Function.comp_apply,a,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast room X i
  refine (ordinal_bound (level_floor hw h) y (x.trans_lt (room X K)) e).trans_eq ?_
  simp only [f,mass,Function.comp_apply,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [orthogonal_columns h.1 (ham_sym ..),same_ham]

omit [Nonempty X] in
theorem level_decay (hw : Budget w D) (h : Frame w t U) {i : ℕ}
    (x : i < Fintype.card (Basis X K)) :
    exp (-level w t U i) ≤ exp (allowance X D t 0+8*vol X)/((i:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (count_weight (fun j => ev (U j) (ham K w t 0)) x).trans ?_
  simpa only [Heat.Z,Heat.weight,one_mul,neg_mul] using Z_bound hw h.1.1 t 0 (le_refl (1:ℝ))

end Spectrum
end HH

/- Track -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Spectrum
open Heat Real

structure Track {X : Type} [Fintype X] [DecidableEq X]
    (w : Edge X → ℝ) (t : ℝ) (R : ∀ k, Op (Basis X k)) (φ : ℕ → ℕ)
    (u : ℕ → Wave X) (a d : ℕ → ℝ) : Prop where
  frame : ∀ k, Frame w t (R k)
  mono : StrictMono φ
  full : ∀ i, Full (u i)
  charge : ∀ i, InSector (u i) (d i)
  fixed : ∀ i, ∀ᶠ n in atTop, density (index w t (R (φ n)) i) = d i
  waves : ∀ i, Tendsto (fun n => extendWave (mode w t (R (φ n)) i)) atTop (𝓝 (u i))
  levels : ∀ i, Tendsto (fun n => level w t (R (φ n)) i) atTop (𝓝 (a i))

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K L M : ℕ} {w : Edge X → ℝ} {D t μ β d E : ℝ}
    {U : Op (Basis X K)} {R : ∀ k, Op (Basis X k)}
    {ψ : Wave X} {φ : ℕ → ℕ}

theorem bounded_levels (hw : Budget w D) (h : ∀ K, Frame w t (R K)) (i : ℕ) :
    ∃ c, ∀ K, level w t (R K) i ∈ Set.Icc (-allowance X D t 0) c := by
  have l : IsBoundedUnder (· ≤ ·) atTop (fun K => level w t (R K) i) := by
    refine ⟨ceiling w D t i,?_⟩
    change ∀ᶠ K in atTop, level w t (R K) i ≤ ceiling w D t i
    filter_upwards [eventually_ge_atTop i] with K k
    exact le_trans (le_add_of_nonneg_right (control hw 0 t 0).1) (level_cap hw (h K) k)
  obtain ⟨c,hc⟩ := l.bddAbove_range
  exact ⟨c,fun K => ⟨by
    have e := level_floor hw (h K) (index w t (R K) i)
    exact neg_le_iff_add_nonneg.mpr e,hc (Set.mem_range_self K)⟩⟩

theorem extract_track (hw : Budget w D) (t : ℝ) :
    ∃ R φ u a d, Track w t R φ u a d := by
  choose R h using fun k => exists_frame k w t
  choose c hc using bounded_levels hw h
  have cp : IsCompact {u : ℕ → Wave X | ∀ i s, u i s ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨u,_,f,hf,hv⟩ := cp.tendsto_subseq (x:=fun K i => extendWave (mode w t (R K) i))
    (fun K i s => abs_le.mp (extend_box ((h K).norm _) s))
  have ca : IsCompact {a : ℕ → ℝ | ∀ i, a i ∈ Set.Icc (-allowance X D t 0) (c i)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨a,_,g,hg,ha⟩ := ca.tendsto_subseq (x:=fun n i => level w t (R (f n)) i)
    (fun n i => hc i _)
  let φ := f ∘ g
  have y : StrictMono φ := hf.comp hg
  have z (i) : Tendsto (fun n => extendWave (mode w t (R (φ n)) i)) atTop (𝓝 (u i)) :=
    (tendsto_pi_nhds.mp hv i).comp hg.tendsto_atTop
  have p (i) : Full (u i) := by
    refine limit_full_of_cost (v:=fun K => mode w t (R K) i) (C:=c i + allowance X D t 0)
      (fun k => (h k).norm _) (fun k => ?_) y (z i)
    have x := (abs_le.mp (atom_control hw ((h k).norm (index w t (R k) i)) t 0)).2
    change cost (mode w t (R k) i) - level w t (R k) i ≤ _ at x
    linarith only [x,(hc i k).2]
  have q (i) : ∃ d, InSector (u i) d ∧
      ∀ᶠ n in atTop, density (index w t (R (φ n)) i) = d := by
    obtain ⟨K,j,e⟩ := (p i).nonzero
    have w' (M) (s : Basis X M) (l : part M (u i) s ≠ 0) :
        ∀ᶠ n in atTop, density (index w t (R (φ n)) i) = density s := by
      filter_upwards [y.tendsto_atTop.eventually (eventually_ge_atTop M),
        (tendsto_pi_nhds.mp (partial_limit (z i) M) s).eventually_ne l] with n hn k
      rw [partial_extend hn,Function.comp_apply] at k
      exact ((h _).2 _ _ k).symm
    refine ⟨_,?_,w' K j e⟩
    intro M s l
    obtain ⟨_,k,b⟩ := ((w' M s l).and (w' K j e)).exists
    exact k.symm.trans b
  choose d k l using q
  exact ⟨R,φ,u,a,d,h,y,p,k,l,z,tendsto_pi_nhds.mp ha⟩

end Spectrum
end HH

/- Residual -/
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
theorem projected (hw : Budget w D) (l : K ≤ L) {v : Vec (Basis X L)} (p : mass v = 1)
    (g : ham L w t μ *ᵥ v = E • v) :
    mass (ham K w t μ *ᵥ (v ∘ grow l) - E • (v ∘ grow l)) ≤
      (allowance X D t μ)^2 * (1-mass (v ∘ grow l)) := by
  let y := v - spread (grow l) (v ∘ grow l)
  have h : ham K w t μ *ᵥ (v ∘ grow l) - E • (v ∘ grow l) =
      (remainder L w t μ *ᵥ y) ∘ grow l := by
    have e : ham L w t μ *ᵥ y =
        E • v - ham L w t μ *ᵥ spread (grow l) (v ∘ grow l) := by rw [← g,mulVec_sub]
    conv_lhs at e => lhs;rw [energy_sum]
    have r := spread_mul (grow_inj l) (same_ham l w t μ) (v ∘ grow l)
    rw [← r]
    funext i
    have c := congrFun e (grow l i)
    have q : y (grow l i) = 0 := by simp [y,spread_on (grow_inj l)]
    simp only [sub_mulVec,mulVec_diagonal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      q,mul_zero,zero_sub] at c
    simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [c]
  rw [h]
  refine (restrict_mass (grow_inj l) _).trans (((control hw L t μ).sq y).trans_eq ?_)
  rw [show mass y = _ from mass_out (grow_inj l) v,p]

theorem Track.field (g : Track w t R φ u a ρ) (i : ℕ) (μ : ℝ) :
    Tendsto (fun n => ev (mode w t (R (φ n)) i) (ham (φ n) w t μ)) atTop
      (𝓝 (a i - μ*(vol X*ρ i))) := by
  refine ((g.levels i).sub_const (μ*(vol X*ρ i))).congr' ?_
  filter_upwards [g.fixed i] with n h
  unfold mode level
  rw [(g.frame (φ n)).field _ 0 μ,h,sub_zero];rfl

omit [Nonempty X] in
theorem residual_limit {l : ℕ → ℝ} {f : ℕ → Vec (Basis X K)}
    (u : Tendsto f atTop (𝓝 (part K ψ))) (e : Tendsto l atTop (𝓝 E)) :
    Tendsto (fun i => mass (ham K w t μ *ᵥ f i - l i • f i)) atTop
      (𝓝 (residual w t μ ψ E K)) := by
  refine mass_limit (tendsto_pi_nhds.mpr fun j => ?_)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]
  exact (tendsto_finsetSum _ fun k _ => (tendsto_pi_nhds.mp u k).const_mul _).sub
    (e.mul (tendsto_pi_nhds.mp u j))

theorem Track.residue (g : Track w t R φ u a ρ) (hw : Budget w D) (i : ℕ) (μ : ℝ) :
    Tendsto (residual w t μ (u i) (a i-μ*(vol X*ρ i))) atTop (𝓝 0) := by
  have h (K : ℕ) : residual w t μ (u i) (a i-μ*(vol X*ρ i)) K ≤
      (allowance X D t μ)^2 * (1-mass (part K (u i))) := by
    have j := partial_limit (g.waves i) K
    apply le_of_tendsto_of_tendsto (residual_limit j (g.field i μ))
      (((mass_limit j).const_sub 1).const_mul _)
    filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop K)] with n e
    rw [partial_extend e]
    exact projected hw e ((g.frame _).norm _)
      (((g.frame _).eigen μ).2 _)
  have y := ((g.full i).const_sub 1).const_mul (allowance X D t μ ^ 2)
  rw [sub_self,mul_zero] at y
  exact squeeze_zero (fun _ => mass_nonneg _) h y

end Spectrum
end HH

/- SpectralDomain -/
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
theorem atomic_norm (hw : Budget w D) {v : Vec (Basis X K)} (p : mass v = 1)
    (g : ham K w t μ *ᵥ v = E • v) :
    mass (diagonal energy *ᵥ v) ≤ (allowance X D t μ + |E|)^2 := by
  have y : diagonal energy *ᵥ v =
      (remainder K w t μ + E • (1 : Op (Basis X K))) *ᵥ v := by
    rw [add_mulVec,smul_mulVec,one_mulVec,← g,energy_sum,sub_mulVec,add_sub_cancel]
  have h := ((control hw K t μ).add ((Bnd.one (I:=Basis X K)).smul E)).sq v
  rw [y]
  simpa [p] using h

omit [Nonempty X] in
theorem Track.domain (g : Track w t R φ u a ρ) (hw : Budget w D) (i : ℕ) : Domain (u i) := by
  refine summable_of_sum_le (fun _ => sq_nonneg _) (cover_bound (fun _ => sq_nonneg _)
    (c:=(allowance X D t 0 + |a i|)^2) (fun K => ?_))
  have m := partial_limit (g.waves i) K
  let b := fun (v : Vec (Basis X K)) => diagonal energy *ᵥ v
  have y : Tendsto (fun n => b (part K (extendWave (mode w t (R (φ n)) i))))
      atTop (𝓝 (b (part K (u i)))) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simp only [b,mulVec_diagonal]
    exact (tendsto_pi_nhds.mp m j).const_mul _
  have l : (∑ s : Basis X K, (phononCost (number s) * u i (number s))^2) =
      mass (b (part K (u i))) := by simp only [mass,b,mulVec_diagonal];rfl
  rw [l]
  apply le_of_tendsto_of_tendsto (mass_limit y)
    (((g.levels i).abs.const_add (allowance X D t 0)).pow 2)
  filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop K)] with n l
  rw [partial_extend l]
  have h (v : Vec (Basis X (φ n))) :
      b (v ∘ grow l) = (diagonal energy *ᵥ v) ∘ grow l := by
    funext j
    simp only [b,mulVec_diagonal,Function.comp_apply];rfl
  rw [h]
  exact (restrict_mass (grow_inj l) _).trans (atomic_norm hw ((g.frame _).norm _)
    ((g.frame _).1.2 _))

omit [Nonempty X] in
theorem energy_of_residue (p : Full ψ) (e : Tendsto (residual w t μ ψ E) atTop (𝓝 0)) :
    Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 E) := by
  have j := (p.sqrt.mul e.sqrt)
  rw [Real.sqrt_zero,mul_zero] at j
  have y : Tendsto (fun K => ev (part K ψ) (ham K w t μ) - E*mass (part K ψ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun K => ?_) j
    rw [Real.norm_eq_abs,ev,mass_dot,← smul_eq_mul,← dotProduct_smul,← dotProduct_sub]
    rw [← mass_dot]
    exact cs (part K ψ) (ham K w t μ *ᵥ part K ψ - E • part K ψ)
  simpa only [zero_add,mul_one,sub_add_cancel] using y.add (p.const_mul E)

end Spectrum
end HH

/- StrongModes -/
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

theorem parallelogram {Y : Type} [Fintype Y] (p q : Vec Y) :
    mass (p-q) = 2 * (mass p + mass q) - mass (p+q) := by
  simp only [mass_dot,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add]
  ring

omit [Nonempty X] in
theorem Track.strong (g : Track w t R φ u a ρ) (i : ℕ) :
    Tendsto (fun n => len (mode w t (R (φ n)) i - part (φ n) (u i))) atTop (𝓝 0) := by
  suffices h : Tendsto (fun n => mass (mode w t (R (φ n)) i - part (φ n) (u i))) atTop
      (𝓝 0) by simpa only [len,Real.sqrt_zero] using h.sqrt
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n =>
    hr.trans_le (mass_nonneg _),?_⟩
  intro r hr
  obtain ⟨K,k⟩ := ((g.full i).eventually (lt_mem_nhds (show 1-r/4 < (1:ℝ) by linarith))).exists
  have l : 4-r < mass (part K (u i) + part K (u i)) := by
    rw [← two_smul ℝ,← len_sq,len_smul,mul_pow,sq_abs,len_sq]
    linarith only [k]
  have m := mass_limit ((partial_limit (g.waves i) K).add_const (part K (u i)))
  filter_upwards [m.eventually (lt_mem_nhds l),
    g.mono.tendsto_atTop.eventually (eventually_ge_atTop K)] with n e b
  rw [partial_extend b] at e
  refine lt_of_le_of_lt ?_ (sub_lt_comm.mp e)
  rw [parallelogram]
  refine sub_le_sub ?_ (restrict_mass (grow_inj b)
    (mode w t (R (φ n)) i + part (φ n) (u i)))
  unfold mode
  rw [(g.frame _).norm]
  linarith only [(g.full i).mass_le (φ n)]

omit [Nonempty X] in
theorem Track.expect (g : Track w t R φ u a ρ) (i : ℕ)
    {A : ∀ K, Op (Basis X K)} (h : ∀ K, Bnd (A K) 1) {c : ℝ}
    (b : Tendsto (fun K => ev (part K (u i)) (A K)) atTop (𝓝 c)) :
    Tendsto (fun n => ev (mode w t (R (φ n)) i) (A (φ n))) atTop (𝓝 c) := by
  have y := (g.strong i).const_mul (2*(1:ℝ))
  rw [mul_zero] at y
  have e : Tendsto (fun n => ev (mode w t (R (φ n)) i) (A (φ n)) -
      ev (part (φ n) (u i)) (A (φ n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) y
    rw [Real.norm_eq_abs]
    exact (h _).diff ((g.frame _).norm _).le ((g.full i).mass_le _)
  simpa only [zero_add,Function.comp_apply,sub_add_cancel] using
    e.add (b.comp g.mono.tendsto_atTop)
end Spectrum
end HH

/- Orthogonal -/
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

theorem dot_cont {Y : Type} [Fintype Y] {p q v z : Vec Y}
    (h : mass q = 1) (k : mass v ≤ 1) :
    |p ⬝ᵥ q - v ⬝ᵥ z| ≤ len (p-v) + len (q-z) := by
  have l : len v ≤ 1 := by simpa only [len,Real.sqrt_one] using Real.sqrt_le_sqrt k
  have m := cs (p-v) q
  rw [sub_dotProduct,len_one h,mul_one] at m
  have n := (cs v (q-z)).trans (mul_le_of_le_one_left (len_nonneg _) l)
  rw [dotProduct_sub] at n
  exact (abs_sub_le _ (v ⬝ᵥ q) _).trans (add_le_add m n)

omit [Nonempty X] in
theorem overlaps {v : Wave X} (p : Full ψ) (q : Full v) :
    ∃ r, HasSum (fun s => ψ s * v s) r ∧
      Tendsto (fun K => part K ψ ⬝ᵥ part K v) atTop (𝓝 r) := by
  have h : Summable (fun s => ψ s * v s) := by
    apply Summable.of_norm_bounded (p.hasSum.summable.add q.hasSum.summable)
    intro s
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (ψ s - v s),sq_nonneg (ψ s + v s)]
  let f (K : ℕ) := univ.image (number (X:=X) (K:=K))
  have l : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun S => ?_
    obtain ⟨M,g⟩ := covered S
    filter_upwards [eventually_ge_atTop M] with K o
    refine g.trans ?_
    intro s hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨grow o j,mem_univ _,rfl⟩
  refine ⟨_,h.hasSum,(h.hasSum.comp l).congr fun K => ?_⟩
  simp only [Function.comp_apply,f,sum_image number_inj.injOn];rfl

theorem Track.ortho (g : Track w t R φ u a ρ) (i j : ℕ) :
    HasSum (fun s => u i s * u j s) (if i = j then (1:ℝ) else 0) := by
  obtain ⟨r,h,l⟩ := overlaps (g.full i) (g.full j)
  have p := (g.strong i).add (g.strong j)
  rw [zero_add] at p
  have d : Tendsto (fun n => mode w t (R (φ n)) i ⬝ᵥ mode w t (R (φ n)) j -
      (part (φ n) (u i) ⬝ᵥ part (φ n) (u j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) p
    rw [Real.norm_eq_abs]
    exact dot_cont ((g.frame _).norm _) ((g.full _).mass_le _)
  have m : Tendsto (fun n => mode w t (R (φ n)) i ⬝ᵥ mode w t (R (φ n)) j)
      atTop (𝓝 r) := by
    simpa only [Function.comp_apply,zero_add,sub_add_cancel] using d.add (l.comp g.mono.tendsto_atTop)
  have b : Tendsto (fun n => mode w t (R (φ n)) i ⬝ᵥ mode w t (R (φ n)) j)
      atTop (𝓝 (if i = j then (1:ℝ) else 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop i),
      g.mono.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hi hj
    unfold mode index
    rw [(g.frame _).1.1]
    by_cases e : i = j
    · simp [e]
    · rw [ite_eq_right e,ite_eq_right (fun q => e (slot_inj _ (hi.trans_lt (room X _))
        (hj.trans_lt (room X _)) q))]
  rwa [← tendsto_nhds_unique m b]
end Spectrum
end HH

/- TightLevels -/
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

theorem penalty {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    {b P : ℝ} (A f : Y → ℝ) (h : ∀ j, 0 ≤ A j + b) (p : ∀ j, 0 ≤ f j)
    (k : n < Fintype.card Y) (e : P ≤ A (slot A n) + b) :
    0 ≤ (∑ j, f j) - ∑ i ∈ range n, f (slot A i) ∧
    P*((∑ j, f j) - ∑ i ∈ range n, f (slot A i)) ≤ ∑ j, (A j+b)*f j := by
  rw [slot_prefix A f k.le,add_sub_cancel_left,slot_prefix A _ k.le]
  refine ⟨sum_nonneg fun _ _ => p _,le_add_of_nonneg_of_le
    (sum_nonneg fun _ _ => mul_nonneg (h _) (p _)) ?_⟩
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (e.trans ?_) (p _)
  exact add_le_add_left (slot_le A (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) b

theorem level_test (hw : Budget w D) (h : Frame w t U)
    {n : ℕ} (k : n ≤ K) {P : ℝ}
    (e : exp (allowance X D t 0+8*vol X)/((n:ℝ)+1) ≤ exp (-P))
    (l : L ≤ K) (v : Vec (Basis X L)) :
    let r := mass v - ∑ i ∈ range n, ((mode w t U i ∘ grow l) ⬝ᵥ v)^2
    0 ≤ r ∧ P*r ≤ ev v (ham L w t 0) + allowance X D t 0 * mass v := by
  let v' := spread (grow l) v
  have a := k.trans_lt (room X K)
  have j := neg_le_neg_iff.mp (exp_le_exp.mp ((level_decay hw h a).trans e))
  have g := penalty (fun i => ev (U i) (ham K w t 0)) (fun i => (U i ⬝ᵥ v')^2)
    (level_floor hw h) (fun _ => sq_nonneg _) a
    (j.trans (le_add_of_nonneg_right (control hw K t 0).1))
  simp only [add_mul,sum_add_distrib,← Finset.mul_sum,h.1.1.parseval,h.1.expect (ham_sym ..),
    v',spread_ev (grow_inj l) (same_ham l w t 0),spread_mass (grow_inj l)] at g
  have z (p : Vec (Basis X K)) : p ⬝ᵥ spread (grow l) v = (p ∘ grow l) ⬝ᵥ v := by
    rw [dotProduct_comm,spread_dot (grow_inj l),dotProduct_comm]
  simp only [z] at g
  exact g
end Spectrum
end HH

/- Parseval -/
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

theorem Track.complete (g : Track w t R φ u a ρ) (hw : Budget w D)
    (v : Vec (Basis X K)) :
    HasSum (fun i => (part K (u i) ⬝ᵥ v)^2) (mass v) := by
  let C := ev v (ham K w t 0) + allowance X D t 0 * mass v
  let r := fun n => mass v - ∑ i ∈ range n, (part K (u i) ⬝ᵥ v)^2
  have e (P : ℝ) : ∀ᶠ n in atTop, 0 ≤ r n ∧ P*r n ≤ C := by
    filter_upwards [(div_succ_limit (exp (allowance X D t 0+8*vol X))).eventually
      (gt_mem_nhds (exp_pos (-P)))] with n hn
    let b := fun j => mass v - ∑ i ∈ range n,
      (part K (extendWave (mode w t (R (φ j)) i)) ⬝ᵥ v)^2
    have l : Tendsto b atTop (𝓝 (r n)) := by
      refine Tendsto.const_sub _ (tendsto_finsetSum _ fun i _ => Tendsto.pow ?_ _)
      simp only [dotProduct]
      exact tendsto_finsetSum _ fun s _ =>
        (tendsto_pi_nhds.mp (partial_limit (g.waves i) K) s).mul_const (v s)
    have p : ∀ᶠ j in atTop, 0 ≤ b j ∧ P*b j ≤ C := by
      filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop n),
        g.mono.tendsto_atTop.eventually (eventually_ge_atTop K)] with j jn jk
      simp only [b,partial_extend jk]
      exact level_test hw (g.frame _) jn hn.le jk v
    exact ⟨ge_of_tendsto l (p.mono fun _ a => a.1),
      le_of_tendsto (l.const_mul _) (p.mono fun _ a => a.2)⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sq_nonneg _)]
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨P,h⟩ := exists_gt (max 0 (C/(mass v-x)))
    have j := (div_lt_iff₀ (sub_pos.mpr hx)).mp (lt_of_le_of_lt (le_max_right ..) h)
    have y : 0 < P := lt_of_le_of_lt (le_max_left ..) h
    filter_upwards [e P] with n hn
    exact sub_lt_sub_iff_left _ |>.mp (lt_of_mul_lt_mul_left (hn.2.trans_lt j) y.le)
  · intro x hx
    filter_upwards [e 0] with n hn
    exact (sub_nonneg.mp hn.1).trans_lt hx

theorem Track.diverges (g : Track w t R φ u a ρ) (hw : Budget w D) :
    Tendsto a atTop atTop := by
  refine tendsto_atTop.2 fun P => ?_
  filter_upwards [(div_succ_limit (exp (allowance X D t 0+8*vol X))).eventually
    (gt_mem_nhds (exp_pos (-P)))] with n hn
  apply ge_of_tendsto (g.levels n)
  filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop n)] with j l
  exact neg_le_neg_iff.mp (exp_le_exp.mp ((level_decay hw (g.frame _)
    (l.trans_lt (room X _))).trans hn.le))

theorem Track.sorted (g : Track w t R φ u a ρ) : Monotone a := by
  intro i j h
  apply le_of_tendsto_of_tendsto (g.levels i) (g.levels j)
  filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hn
  exact slot_le (fun s => ev (R (φ n) s) (ham (φ n) w t 0)) h (hn.trans_lt (room X _))
end Spectrum
end HH

/- Majorant -/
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

theorem decay_series : Summable (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) := by
  refine summable_of_sum_range_le (c:=2) (fun i => by positivity) fun n => ?_
  let f := fun i : ℕ => (2:ℝ)/((i:ℝ)+1)
  have e (i : ℕ) : (1:ℝ)/((i:ℝ)+1)^2 ≤ f i - f (i+1) := by
    simp only [f,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith [(Nat.cast_nonneg (α:=ℝ) i)]
  refine (sum_le_sum fun i _ => e i).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f;positivity)).trans_eq (by simp [f])

def shield (X : Type) [Fintype X] (D t μ β : ℝ) (i : ℕ) :=
  exp (β*(|μ| * vol X)) *
   exp (β/2*allowance X D t 0 + 4*((β/2+1)/(β/2))*vol X)^2 *
   (1/((i:ℝ)+1)^2)

omit [DecidableEq X] [Nonempty X] in
theorem shield_sum : Summable (shield X D t μ β) := by
  unfold shield
  exact decay_series.mul_left _

theorem weight_bound (hw : Budget w D) (h : Frame w t U) (μ : ℝ) (hb : 0 < β)
    {i : ℕ} (k : i < Fintype.card (Basis X K)) :
    Heat.weight (ham K w t μ) U β (index w t U i) ≤ shield X D t μ β i := by
  let a := fun s => ev (U s) (ham K w t 0)
  let c := exp (β/2*allowance X D t 0 + 4*((β/2+1)/(β/2))*vol X)
  have j : exp (-(β/2)*a (slot a i)) ≤ c/((i:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (count_decay a (half_pos hb).le k).trans
      (Z_geom hw h.1.1 t 0 (geom_high (half_pos hb)))
  have e : μ*(vol X*density (slot a i)) ≤ |μ| * vol X := by
    rw [← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (vol_pos X)]
    exact mul_le_of_le_one_right (by have := vol_pos X;positivity) (density_box _)
  rw [Heat.weight,h.field _ 0 μ,sub_zero]
  change exp (-β*(a (slot a i)-μ*(vol X*density (slot a i)))) ≤
    exp (β*(|μ| * vol X))*c^2*(1/((i:ℝ)+1)^2)
  refine le_trans ?_ (show exp (β*(|μ| * vol X)) * exp (-(β/2)*a (slot a i))^2 ≤ _ from ?_)
  · rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left e hb.le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le j 2) (exp_pos _).le).trans_eq ?_
  rw [div_pow,← mul_div_assoc,one_div,div_eq_mul_inv]
end Spectrum
end HH

/- SpectralTrace -/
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

def entry (w : Edge X → ℝ) (t μ β : ℝ) (U : Op (Basis X K))
    (f : Basis X K → ℝ) (i : ℕ) :=
  if i < Fintype.card (Basis X K) then
    Heat.weight (ham K w t μ) U β (index w t U i) * f (index w t U i) else 0

omit [Nonempty X] in
theorem entry_sum (w : Edge X → ℝ) (t μ β : ℝ) (U : Op (Basis X K)) (f : Basis X K → ℝ) :
    (∑' i, entry w t μ β U f i) = ∑ j, Heat.weight (ham K w t μ) U β j * f j := by
  let n := Fintype.card (Basis X K)
  rw [tsum_eq_sum (s:=range n)]
  · refine Eq.trans ?_ (slot_sum (fun i => ev (U i) (ham K w t 0)) _)
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  intro i hi
  exact ite_eq_right (mt mem_range.mpr hi)

theorem Track.trace (g : Track w t R φ u a ρ) (hw : Budget w D) (hb : 0 < β)
    (μ : ℝ) {F : ∀ k, Basis X k → ℝ} {f : ℕ → ℝ}
    (b : ∀ k, Box (F k))
    (v : ∀ i, Tendsto (fun n => F (φ n) (index w t (R (φ n)) i)) atTop (𝓝 (f i))) :
    Summable (fun i => boltz a ρ (vol X) μ β i * f i) ∧
    Tendsto (fun n => ∑ j, Heat.weight (ham (φ n) w t μ) (R (φ n)) β j * F (φ n) j)
      atTop (𝓝 (∑' i, boltz a ρ (vol X) μ β i * f i)) := by
  let B := fun n => entry w t μ β (R (φ n)) (F (φ n))
  have e (i : ℕ) : Tendsto (fun n => B n i) atTop (𝓝 (boltz a ρ (vol X) μ β i * f i)) := by
    refine (((g.field i μ).const_mul (-β)).rexp.mul (v i)).congr' ?_
    filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop i)] with n h
    exact (ite_eq_left (h.trans_lt (room X _))).symm
  have d (n i : ℕ) : ‖B n i‖ ≤ shield X D t μ β i := by
    simp only [B,entry,Real.norm_eq_abs]
    split
    · rename_i h
      rw [abs_mul,abs_of_pos (weight_pos ..)]
      exact (mul_le_of_le_one_right (weight_pos ..).le (b _ _)).trans
        (weight_bound hw (g.frame _) μ hb h)
    · rw [abs_zero]
      unfold shield
      positivity
  refine ⟨Summable.of_norm_bounded shield_sum (fun i =>
    le_of_tendsto (e i).norm (Eventually.of_forall fun n => d n i)),?_⟩
  exact (tendsto_tsum_of_dominated_convergence (f:=B) shield_sum e
    (Eventually.of_forall d)).congr fun n => entry_sum ..
end Spectrum
end HH

/- ExactZ -/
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
theorem Track.limit_sup (g : Track w t R φ u a ρ) {H : ∀ k, Op (Basis X k) → ℝ}
    (o : ∀ {i j} {A : Op (Basis X i)} {B : Op (Basis X j)},
      Frame w t A → Frame w t B → i ≤ j → H i A ≤ H j B)
    (h : Tendsto (fun n => H (φ n) (R (φ n))) atTop (𝓝 d)) :
    d = sSup {x : ℝ | ∃ (k : ℕ) (U : Op (Basis X k)), Frame w t U ∧ H k U = x} := by
  have l (k) (A : Op (Basis X k)) (u : Frame w t A) : H k A ≤ d := by
    apply ge_of_tendsto h
    filter_upwards [g.mono.tendsto_atTop.eventually (eventually_ge_atTop k)] with i y
    exact o u (g.frame _) y
  have b : BddAbove {x : ℝ | ∃ (k : ℕ) (U : Op (Basis X k)), Frame w t U ∧ H k U = x} := by
    refine ⟨d,?_⟩
    rintro _ ⟨i,A,f,rfl⟩
    exact l i A f
  refine le_antisymm (le_of_tendsto h (Eventually.of_forall fun i =>
    le_csSup b ⟨φ i,_,g.frame _,rfl⟩)) (csSup_le ⟨_,0,_,g.frame _,rfl⟩ ?_)
  rintro _ ⟨i,A,f,rfl⟩
  exact l i A f

theorem Track.total (g : Track w t R φ u a ρ) (hw : Budget w D) (hb : 0 < β) (μ : ℝ) :
    HasSum (boltz a ρ (vol X) μ β) (partition w t μ β) := by
  have p := g.trace hw hb μ (F:=fun _ _ => 1) (f:=fun _ => 1)
    (fun _ _ => by norm_num) (fun _ => tendsto_const_nhds)
  simp only [mul_one] at p
  have k := g.limit_sup (H:=fun k U => Z (ham k w t μ) U β)
    (fun s r l => growth s r l μ β) p.2
  have e := p.1.hasSum
  rw [k] at e
  exact e

theorem Track.restricted (g : Track w t R φ u a ρ) (hw : Budget w D) (hb : 0 < β) (μ d : ℝ) :
    HasSum (fun i => if ρ i = d then boltz a ρ (vol X) μ β i else 0) (canonZ w t μ β d) := by
  have p := g.trace hw hb μ (F:=fun _ s => if density s = d then 1 else 0)
    (f:=fun i => if ρ i = d then 1 else 0)
    (fun _ _ => by dsimp only; split <;> norm_num) (fun i => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [g.fixed i] with n hn
      rw [hn])
  simp only [mul_ite,mul_one,mul_zero] at p
  have k := g.limit_sup (H:=fun k U => blockZ w t μ β U d)
    (fun s r l => block_mono s r l μ β d) p.2
  have e := p.1.hasSum
  rw [k] at e
  exact e
end Spectrum
end HH
