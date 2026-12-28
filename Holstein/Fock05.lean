module

public import Holstein.Fock04

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- Blocks -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {Y : Type} [Fintype Y] [DecidableEq Y] {A U V : Op Y} {v u : Vec Y}
variable (p : Y → ℝ)

abbrev Slot (d : ℝ) := {i : Y // p i = d}

def block (A : Op Y) (d : ℝ) : Op (Slot p d) := A.submatrix Subtype.val Subtype.val

def lift {d : ℝ} (v : Vec (Slot p d)) (i : Y) := if h : p i = d then v ⟨i,h⟩ else 0

omit [DecidableEq Y] in
theorem slot_dot {d : ℝ} (u : Vec (Slot p d)) (f : Vec Y) :
    lift p u ⬝ᵥ f = ∑ i, u i * f i := by
  rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype (fun i => p i = d)]
  nth_rw 1 [← add_zero (∑ i, u i * f (i: Y))]
  congr 1
  · exact sum_congr rfl fun i _ => by simp only [lift,dite_eq_left i.property]
  · exact sum_eq_zero fun i _ => by simp only [lift,dite_eq_right i.property,zero_mul]

omit [DecidableEq Y] in
theorem lifted_dot {d : ℝ} (u v : Vec (Slot p d)) :
    lift p u ⬝ᵥ lift p v = u ⬝ᵥ v := by
  rw [slot_dot,dotProduct]
  exact sum_congr rfl fun i _ => by simp only [lift,dite_eq_left i.property]

omit [DecidableEq Y] in
theorem lifted_eigen (c : ∀ i j, p i ≠ p j → A i j = 0) {d r : ℝ}
    {v : Vec (Slot p d)} (e : block p A d *ᵥ v = r • v) :
    A *ᵥ lift p v = r • lift p v := by
  funext i
  change A i ⬝ᵥ lift p v = r * lift p v i
  rw [dotProduct_comm,slot_dot]
  by_cases h : p i = d
  · rw [lift,dite_eq_left h]
    exact (sum_congr rfl (fun _ _ => mul_comm ..)).trans (congrFun e ⟨i,h⟩)
  · have f (j : Slot p d) : A i j = 0 := c i j (by rwa [j.property])
    simp [lift,h,f]

theorem simultaneous (a : Aᵀ = A) (c : ∀ i j, p i ≠ p j → A i j = 0) :
    ∃ U, Resolves A U ∧ ∀ i j, U i j ≠ 0 → p j = p i := by
  choose B h using fun d => resolves_sym (A:=block p A d)
    (congrArg (fun M => block p M d) a)
  let u (i : Y) := B (p i) ⟨i,rfl⟩
  let V : Op Y := of fun i => lift p (u i)
  have k (i j : Y) (v : V i j ≠ 0) : p j = p i := by
    by_contra g;exact v (by simp [V,lift,g])
  refine ⟨V,resolves_of_eigs ?_ (fun i => ev (u i) (block p A (p i))) ?_,k⟩
  · intro i j
    by_cases e : p j = p i
    · have z (x : Y) (d : ℝ) (g : p x = d) : V x = lift p (B d ⟨x,g⟩) := by subst d; rfl
      rw [z i _ rfl,z j _ e,lifted_dot,(h (p i)).1]
      simp
    · have g : i ≠ j := fun r => e (congrArg p r.symm)
      rw [ite_eq_right g,dotProduct]
      apply sum_eq_zero
      intro s _
      by_cases hi : V i s = 0
      · simp [hi]
      have hj : V j s = 0 := by
        by_contra v;exact e ((k j s v).symm.trans (k i s hi))
      simp [hj]
  · intro i
    exact lifted_eigen p c ((h (p i)).2 ⟨i,rfl⟩)

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}

theorem exists_frame [Nonempty X] (K : ℕ) (w : Edge X → ℝ) (t : ℝ) :
    ∃ U : Op (Basis X K), Frame w t U :=
  simultaneous density (ham_sym K w t 0) (fun _ _ h => ham_between h w t 0)

end Heat
end HH

/- Frame -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {Y : Type} [Fintype Y] [DecidableEq Y] {A U V : Op Y} {v u : Vec Y}
variable (A U : Op Y) (β : ℝ)

omit [DecidableEq Y] in
theorem weight_pos (i : Y) : 0 < weight A U β i := exp_pos _
omit [DecidableEq Y] in
theorem Z_pos [Nonempty Y] : 0 < Z A U β :=
  sum_pos (fun i _ => weight_pos A U β i) univ_nonempty
omit [DecidableEq Y] in
theorem prob_pos [Nonempty Y] (i : Y) : 0 < prob A U β i :=
  div_pos (weight_pos ..) (Z_pos ..)
omit [DecidableEq Y] in
theorem prob_sum [Nonempty Y] : ∑ i, prob A U β i = 1 := by
  rw [show prob A U β = fun i => weight A U β i / Z A U β from rfl,← Finset.sum_div]
  exact div_self (Z_pos ..).ne'

section State

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
variable [Nonempty X]

omit [Nonempty X] in
theorem Frame.norm (h : Frame w t U) (i : Basis X K) : mass (U i) = 1 :=
  h.1.1.mass_eq _

theorem Frame.field (h : Frame w t U) (i : Basis X K) (μ ν : ℝ) :
    ev (U i) (ham K w t ν) =
      ev (U i) (ham K w t μ) - (ν-μ)*(vol X*density i) := by
  simp only [ham,ev_sub,ev_smul,sector_total (h.norm i) (h.2 i),vol]
  ring

theorem Frame.eigen (h : Frame w t U) (μ : ℝ) : Resolves (ham K w t μ) U := by
  refine ⟨h.1.1,?_⟩
  intro i
  have e := h.1.2 i
  have g : (diagonal total) *ᵥ U i = (vol X*density i) • U i := by
    funext j
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases n : U i j = 0
    · simp [n]
    rw [density_total,h.2 i j n,vol]
  rw [h.field i 0 μ,sub_zero]
  simp only [ham,zero_smul,sub_zero] at e
  rw [ham,sub_mulVec,smul_mulVec,g,e,sub_smul]
  simp only [ham,zero_smul,sub_zero,mul_smul]

end State
end Heat
end HH

/- Jensen -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {Y : Type} [Fintype Y]

theorem tangent (x y : ℝ) : exp y * (x-y+1) ≤ exp x := by
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring

theorem jensen_exp {p : Y → ℝ} (h : ∀ i, 0 ≤ p i) (s : ∑ i, p i = 1)
    (a : Y → ℝ) {v : ℝ} (e : ∑ i, p i * a i = v) : exp v ≤ ∑ i, p i * exp (a i) := by
  calc
    _ = ∑ i, p i * (exp v * (a i-v+1)) := by
      simp_rw [mul_left_comm (p _) (exp v)]
      rw [← mul_sum]
      simp_rw [mul_add,mul_sub,mul_one]
      rw [sum_add_distrib,sum_sub_distrib,e,← Finset.sum_mul,s]
      ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (tangent ..) (h _)

variable [DecidableEq Y] {A U : Op Y}

theorem exp_expect (a : Aᵀ = A) (u : Resolves A U)
    {v : Vec Y} (h : mass v = 1) (β : ℝ) :
    exp (-β*ev v A) ≤ ∑ i, (U i ⬝ᵥ v)^2 * weight A U β i := by
  apply jensen_exp (fun i => sq_nonneg (U i ⬝ᵥ v))
    ((u.1.parseval v).trans h) (fun i => -β*ev (U i) A)
  rw [← u.expect a v,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem bottom_Z [Nonempty Y] (a : Aᵀ = A) (u : Resolves A U) (β : ℝ) :
    exp (-β*bottom A) ≤ Z A U β := by
  refine (exp_expect a u (wins A).1 β).trans (sum_le_sum fun i _ => ?_)
  have b := cs (U i) (winner A)
  rw [len_one (u.1.mass_eq i),len_one (wins A).1,mul_one] at b
  exact mul_le_of_le_one_left (weight_pos ..).le (by
    nlinarith only [(abs_le.mp b).1,(abs_le.mp b).2])

theorem mono_Z {X : Type} [Fintype X] [DecidableEq X] {B V : Op X}
    (b : Bᵀ = B) (g : Resolves B V) (u : Ortho U)
    (f : Y → X) (hf : Function.Injective f) (e : ∀ i j, B (f i) (f j) = A i j) (β : ℝ) :
    Z A U β ≤ Z B V β := by
  have j (i : Y) := exp_expect b g ((spread_mass hf (U i)).trans (u.mass_eq i)) β
  simp_rw [spread_ev hf e] at j
  refine (sum_le_sum (s:=univ) (fun i _ => j i)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [← Finset.sum_mul]
  apply mul_le_of_le_one_left (weight_pos ..).le
  simp_rw [dotProduct_comm (V k),spread_dot hf]
  rw [u.parseval]
  exact (restrict_mass hf _).trans_eq (g.1.mass_eq k)

end Heat
end HH

/- HeatBound -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {β r : ℝ}

def GeomBound (β r : ℝ) := 0 < β ∧ 1 ≤ r ∧ 1 + r * exp (-β) ≤ r

theorem geom_high (h : 0 < β) : GeomBound β ((β+1)/β) := by
  refine ⟨h,(one_le_div h).mpr (by linarith),?_⟩
  have e := exp_pos β
  rw [exp_neg,← div_eq_mul_inv,← le_sub_iff_add_le',div_le_iff₀ e]
  field_simp
  linarith [add_one_le_exp β]

theorem oscillator_Z (h : GeomBound β r) (K : ℕ) :
    ∑ i : Ph K, exp (-β * i.val) ≤ r := by
  induction K with
  | zero => simpa [Ph] using h.2.1
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,mul_zero,exp_zero,Fin.val_succ,
      Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add,← Finset.sum_mul]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ih (exp_pos _).le) _) h.2.2

theorem ion_Z (h : GeomBound β r) (K : ℕ) :
    ∑ i : Ion K, exp (-β * atom i) ≤ 4*r := by
  rw [Fintype.sum_prod_type]
  have a (j : Label) : ∑ i : Ph K, exp (-β * atom (j,i)) ≤ r := by
    refine le_trans (sum_le_sum fun i _ => ?_) (oscillator_Z h K)
    rw [exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (by split <;> norm_num))
      (by linarith [h.1])
  refine (sum_le_sum fun j _ => a j).trans ?_
  norm_num [Label]

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
theorem atom_Z (X : Type) [Fintype X] [DecidableEq X] (h : GeomBound β r) (K : ℕ) :
    ∑ i : Basis X K, exp (-β * energy i) ≤ exp (4*r*vol X) := by
  have j : (∑ i : Ion K, exp (-β * atom i)) ≤ exp (4*r) :=
    (ion_Z h K).trans (by linarith [add_one_le_exp (4*r)])
  simp only [energy,Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : Site X => Ion K) (fun _ i => exp (-β*atom i))]
  have h' : (∏ _ : Site X, exp (4*r)) = exp (4*r*vol X) := by
    rw [← Real.exp_sum,sum_const_univ,size_sites,vol,mul_comm]
  rw [← h',prod_const,prod_const]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) j _

theorem atom_Jensen {v : Vec (Basis X K)} (h : mass v = 1) (β : ℝ) :
    exp (-β * cost v) ≤ ∑ i, v i ^ 2 * exp (-β * energy i) := by
  apply jensen_exp (fun i => sq_nonneg (v i)) h (fun i => -β * energy i)
  rw [cost,ev_diag,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem Z_geom (hw : Budget w D) (g : Ortho U) (t μ : ℝ) (h : GeomBound β r) :
    Z (ham K w t μ) U β ≤ exp (β*allowance X D t μ+4*r*vol X) := by
  have a (i : Basis X K) :
      weight (ham K w t μ) U β i ≤ exp (β*allowance X D t μ) *
        ∑ s, U i s ^ 2 * exp (-β*energy s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (atom_Jensen (g.mass_eq i) β) (exp_pos _).le)
    rw [weight,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left
      (abs_le.mp (atom_control hw (g.mass_eq i) t μ)).2 (show 0 ≤ β from h.1.le)]
  refine (sum_le_sum (s:=univ) (fun i _ => a i)).trans ?_
  rw [← mul_sum,exp_add,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine le_trans ?_ (atom_Z X h K)
  apply sum_le_sum
  intro s _
  rw [← Finset.sum_mul]
  have e : ∑ i, U i s ^ 2 = 1 := g.T.mass_eq s
  rw [e,one_mul]

theorem Z_bound (hw : Budget w D) (g : Ortho U) (t μ : ℝ) (h : 1 ≤ β) :
    Z (ham K w t μ) U β ≤ exp (β*allowance X D t μ+8*vol X) := by
  have b : GeomBound β 2 := by
    refine ⟨by linarith,by norm_num,?_⟩
    have e : exp (-β) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp β])
    linarith
  convert Z_geom hw g t μ b using 1
  ring_nf

end Heat
end HH

/- Partition -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}

omit [Nonempty X] in
theorem le_partition (hw : Budget w D) (hβ : 1 ≤ β)
    (h : Frame w t U) (μ : ℝ) : Z (ham K w t μ) U β ≤ partition w t μ β := by
  unfold partition
  refine le_csSup ?_ ⟨K,U,h,rfl⟩
  refine ⟨exp (β * allowance X D t μ + 8*vol X),?_⟩
  rintro _ ⟨L,V,k,rfl⟩
  exact Z_bound hw k.1.1 t μ hβ

theorem partition_pos (hw : Budget w D) (t μ : ℝ) (hβ : 1 ≤ β) :
    0 < partition w t μ β := by
  obtain ⟨U,g⟩ := exists_frame 0 w t
  exact (Z_pos ..).trans_le (le_partition hw hβ g μ)

theorem growth (a : Frame w t U) (b : Frame w t V) (k : K ≤ L) (μ β : ℝ) :
    Z (ham K w t μ) U β ≤ Z (ham L w t μ) V β :=
  mono_Z (ham_sym ..) (b.eigen μ) a.1.1 (grow k) (grow_inj k) (same_ham k w t μ) β

theorem partition_limit (hw : Budget w D) (hβ : 1 ≤ β) (a : ∀ k, Frame w t (R k)) (μ : ℝ) :
    Tendsto (fun K => Z (ham K w t μ) (R K) β) atTop (𝓝 (partition w t μ β)) := by
  have b : BddAbove (Set.range fun K => Z (ham K w t μ) (R K) β) :=
    ⟨_,Set.forall_mem_range.mpr fun K => le_partition hw hβ (a K) μ⟩
  have g : Monotone fun K => Z (ham K w t μ) (R K) β :=
    fun i j h => growth (a i) (a j) h μ β
  have e : partition w t μ β = ⨆ K, Z (ham K w t μ) (R K) β := by
    refine le_antisymm ?_ (ciSup_le fun i => le_partition hw hβ (a i) μ)
    refine csSup_le ⟨_,0,R 0,a 0,rfl⟩ ?_
    rintro _ ⟨j,V,k,rfl⟩
    exact (growth k (a j) le_rfl μ β).trans (le_ciSup b j)
  rw [e]
  exact tendsto_atTop_ciSup g b

theorem partition_lower (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    exp (-β*groundE w t μ) ≤ partition w t μ β := by
  apply le_of_tendsto ((Real.continuous_exp.tendsto _).comp ((bottom_limit hw t μ).const_mul (-β)))
  apply Eventually.of_forall
  intro K
  obtain ⟨U,a⟩ := exists_frame K w t
  exact (bottom_Z (ham_sym ..) (a.eigen μ) β).trans (le_partition hw hβ a μ)

theorem partition_upper (hw : Budget w D) (hβ : 1 ≤ β) (t μ : ℝ) :
    partition w t μ β ≤ exp (β*allowance X D t μ+8*vol X) := by
  choose R h using fun k => exists_frame k w t
  exact le_of_tendsto (partition_limit hw hβ h μ)
    (Eventually.of_forall fun k => Z_bound hw (h k).1.1 t μ hβ)

end Heat
end HH

/- Root -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {Y : Type} [Fintype Y] {A U : Op Y}

def hs (M N : Op Y) := ∑ i, M i ⬝ᵥ N i

def mix (U : Op Y) (a : Y → ℝ) : Op Y :=
  of fun i j => ∑ k, a k * U k i * U k j

def root (A U : Op Y) (β : ℝ) := mix U (weight A U (β/2))

theorem hs_mix (U M : Op Y) (a : Y → ℝ) :
    hs (mix U a) M = ∑ i, a i * ev (U i) M := by
  simp only [hs,mix,of_apply,dotProduct,ev,mulVec,Finset.sum_mul,Finset.mul_sum]
  simp only [mul_assoc]
  rw [sum_comm]
  simp_rw [show ∀ j, (∑ i, ∑ k, a k * (U k i * (U k j * M i j))) =
    ∑ k, ∑ i, a k * (U k i * (U k j * M i j)) from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mix_ev (U : Op Y) (a v : Y → ℝ) :
    ev v (mix U a) = ∑ i, a i * (U i ⬝ᵥ v)^2 := by
  have p (i : Y) : (mix U a *ᵥ v) i = ∑ k, a k * U k i * (U k ⬝ᵥ v) := by
    simp only [mix,mulVec,of_apply,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  rw [ev,dotProduct]
  simp only [p,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sq,← mul_assoc,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem weight_sq (A U : Op Y) (β : ℝ) (i : Y) :
    weight A U (β/2) i ^ 2 = weight A U β i := by
  rw [weight,weight,sq,← exp_add]
  congr 1;ring

variable [DecidableEq Y]

theorem mix_eq (U : Op Y) (a : Y → ℝ) :
    mix U a = Uᵀ * diagonal a * U := by
  ext i j
  simp only [mix,of_apply,Matrix.mul_apply,Matrix.diagonal_apply,transpose_apply]
  simp
  exact sum_congr rfl fun _ _ => by ring

theorem root_sq (h : Ortho U) (A : Op Y) (β : ℝ) :
    (root A U β)ᵀ * root A U β = mix U (weight A U β) := by
  simp only [root,mix_eq,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᵀ,h.right,one_mul,← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  simp_rw [← sq,weight_sq]

omit [DecidableEq Y] in
theorem hs_square (M N : Op Y) : hs (Mᵀ * M) N = ∑ i, ev (M i) N := by
  have e : Mᵀ * M = mix M (fun _ => 1) := by ext; simp [Matrix.mul_apply,mix]
  simp [e,hs_mix]

theorem root_trace (h : Ortho U) (A M : Op Y) (β : ℝ) :
    ∑ i, ev (root A U β i) M = ∑ i, weight A U β i * ev (U i) M := by
  rw [← hs_square,root_sq h,hs_mix]

theorem root_mass (h : Ortho U) (A : Op Y) (β : ℝ) :
    ∑ i, mass (root A U β i) = Z A U β := by
  have e := root_trace h A 1 β
  simpa only [ev,one_mulVec,← mass_dot,h.mass_eq,mul_one,Z] using e

theorem root_lower (h : Resolves A U) (a : Aᵀ = A) {v : Vec Y} (hv : mass v = 1) (β : ℝ) :
    exp (-(β/2)*ev v A) ≤ ev v (root A U β) := by
  rw [root,mix_ev]
  exact (exp_expect a h hv _).trans_eq (sum_congr rfl fun _ _ => mul_comm ..)

end Heat
end HH

/- ThermalPad -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

def pad {Y X : Type} (e : Y → X) (M : Op Y) : Op X :=
  of (Function.extend e (fun i => spread e (M i)) (fun _ => 0))

variable {Y X : Type} [Fintype Y] [Fintype X] {e : Y → X} {M N : Op X}

omit [Fintype Y] [Fintype X] in
theorem pad_row (he : Function.Injective e) (A : Op Y) (i : Y) :
    pad e A (e i) = spread e (A i) :=
  he.extend_apply (fun j => spread e (A j)) (fun _ => (0 : Vec X)) i

omit [Fintype Y] [Fintype X] in
theorem pad_off (A : Op Y) {i : X} (hi : i ∉ Set.range e) : pad e A i = 0 :=
  Function.extend_apply' (fun j => spread e (A j)) (fun _ => (0 : Vec X)) _ hi

theorem pad_mass (he : Function.Injective e) (A : Op Y) :
    ∑ i, mass (pad e A i) = ∑ i, mass (A i) := by
  symm
  exact Fintype.sum_of_injective e he _ _ (fun i h => by rw [pad_off A h];simp [mass])
    (fun i => by rw [pad_row he,spread_mass he])

theorem pad_ev (he : Function.Injective e) (A : Op Y) (B : Op X) :
    ∑ i, ev (pad e A i) B = ∑ i, ev (A i) (B.submatrix e e) := by
  symm
  exact Fintype.sum_of_injective e he _ _ (fun i h => by rw [pad_off A h];simp [ev])
    (fun i => by rw [pad_row he,spread_ev he (A:=B.submatrix e e) (fun _ _ => rfl)])

theorem pad_hs (he : Function.Injective e) (A : Op Y) (B : Op X) :
    hs (pad e A) B = hs A (B.submatrix e e) := by
  symm
  exact Fintype.sum_of_injective e he _ _
    (fun i h => by rw [pad_off A h,zero_dotProduct])
    (fun i => by rw [pad_row he,spread_dot he];rfl)

theorem hs_sub (M N : Op X) :
    ∑ i, mass (M i-N i) = (∑ i, mass (M i))+(∑ i, mass (N i))-2*hs M N := by
  simp only [hs,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [mass_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (N i) (M i),
      mass_dot,mass_dot]
    ring

variable [DecidableEq X] [DecidableEq Y] {A U : Op Y} {B V : Op X}
omit [DecidableEq Y] in
theorem hs_lower (he : Function.Injective e) (h : ∀ i j, B (e i) (e j) = A i j)
    (a : ∀ i, mass (U i) = 1) (b : Resolves B V) (y : Bᵀ = B) (β : ℝ) :
    Z A U β ≤ hs (pad e (root A U β)) (root B V β) := by
  rw [pad_hs he,root,hs_mix]
  apply sum_le_sum
  intro i _
  have d := root_lower b y ((spread_mass he (U i)).trans (a i)) β
  rw [spread_ev he h,spread_ev he (A:=(root B V β).submatrix e e) (fun _ _ => rfl)] at d
  rw [← weight_sq,sq]
  exact mul_le_mul_of_nonneg_left d (weight_pos ..).le

theorem root_dist (he : Function.Injective e) (h : ∀ i j, B (e i) (e j) = A i j)
    (a : Ortho U) (b : Resolves B V) (y : Bᵀ = B) (β : ℝ) :
    ∑ i, mass (pad e (root A U β) i - root B V β i) ≤ Z B V β - Z A U β := by
  rw [hs_sub,pad_mass he,root_mass a,root_mass b.1]
  linarith only [hs_lower he h a.mass_eq b y β]

end Heat
end HH

/- HeatDistance -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {Y X : Type} [Fintype Y] [Fintype X] {e : Y → X} {M N : Op X}

theorem change_ev {F : Op X} (b : Bnd F 1) (v u : Vec X) :
    |ev v F - ev u F| ≤ len (v-u) * len v + len (v-u) * len u := by
  rw [show ev v F - ev u F = (v-u) ⬝ᵥ (F *ᵥ v) + u ⬝ᵥ (F *ᵥ (v-u)) by
    rw [ev,ev,sub_dotProduct,mulVec_sub,dotProduct_sub];ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · simpa using b.test (v-u) v
  · simpa [mul_comm] using b.test u (v-u)

theorem cs_rows (P Q : X → Vec X) :
    ∑ i, len (P i) * len (Q i) ≤
      √(∑ i, mass (P i)) * √(∑ i, mass (Q i)) := by
  have h := (le_abs_self _).trans (cs (fun i => len (P i)) (fun i => len (Q i)))
  simpa only [dotProduct,show ∀ A : X → Vec X,
    len (fun i => len (A i)) = √(∑ i, mass (A i)) by
      intro A; rw [len,mass];simp only [len_sq]] using h

theorem row_bound {F : Op X} (b : Bnd F 1) (M N : Op X) :
    |(∑ i, ev (M i) F) - (∑ i, ev (N i) F)| ≤
      √(∑ i, mass (M i-N i)) * (√(∑ i, mass (M i)) + √(∑ i, mass (N i))) := by
  rw [← sum_sub_distrib,mul_add]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => change_ev b (M i) (N i)).trans ?_)
  rw [sum_add_distrib]
  exact add_le_add (cs_rows (fun i => M i-N i) M) (cs_rows (fun i => M i-N i) N)

variable [DecidableEq X] [DecidableEq Y] {A U : Op Y} {B V : Op X}
theorem heat_compare (he : Function.Injective e) (h : ∀ i j, B (e i) (e j) = A i j)
    (a : Ortho U) (b : Resolves B V) (y : Bᵀ = B) (β : ℝ) {F : Op X} (f : Bnd F 1) :
    |(∑ i, weight A U β i * ev (spread e (U i)) F) -
      (∑ i, weight B V β i * ev (V i) F)| ≤
      √(Z B V β - Z A U β) * (√(Z A U β) + √(Z B V β)) := by
  have r := row_bound f (pad e (root A U β)) (root B V β)
  rw [pad_ev he,root_trace a,root_trace b.1,pad_mass he,root_mass a,root_mass b.1] at r
  simp_rw [spread_ev he (A:=F.submatrix e e) (fun _ _ => rfl)]
  exact r.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (root_dist he h a b y β))
    (by positivity))

end Heat
end HH

/- HeatLimit -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

def raw {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (w : Edge X → ℝ) (t μ β : ℝ) (U : Op (Basis X K))
    (F : Op (Basis X K)) := ∑ i, weight (ham K w t μ) U β i * ev (U i) F

def error {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} (w : Edge X → ℝ) (t μ β : ℝ)
    (U : Op (Basis X K)) :=
  √(partition w t μ β - Z (ham K w t μ) U β) * (√(partition w t μ β) + √(partition w t μ β))

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}
    {F : ∀ k, Op (Basis X k)}

omit [Nonempty X] in
theorem error_nonneg (w : Edge X → ℝ) (t μ β : ℝ) (U : Op (Basis X K)) :
    0 ≤ error w t μ β U := by unfold error;positivity

theorem error_limit (hw : Budget w D) (hβ : 1 ≤ β)
    (a : ∀ k, Frame w t (R k)) (μ : ℝ) :
    Tendsto (fun K => error w t μ β (R K)) atTop (𝓝 0) := by
  let z := partition w t μ β
  simpa only [error,z,sub_self,sqrt_zero,zero_mul] using
    (((partition_limit hw hβ a μ).const_sub z).sqrt.mul_const (√z+√z))

omit [Nonempty X] in
theorem raw_le (hw : Budget w D) (hβ : 1 ≤ β)
    (a : Frame w t U) (μ : ℝ) (f : Bnd (F K) 1) :
    raw w t μ β U (F K) ≤ partition w t μ β := by
  refine le_trans ?_ (le_partition hw hβ a μ)
  apply sum_le_sum
  intro i hi
  apply mul_le_of_le_one_right (weight_pos ..).le
  simpa [a.norm i] using (abs_le.mp (f.expect (U i))).2

omit [Nonempty X] in
theorem pad_part (h : K ≤ L) (v : Vec (Basis X K)) :
    part L (extendWave v) = spread (grow h) v := by
  funext i
  by_cases e : i ∈ Set.range (grow h)
  · obtain ⟨s,rfl⟩ := e
    unfold part extendWave
    rw [number_grow,spread_on number_inj,spread_on (grow_inj h)]
  rw [spread_off v e]
  refine spread_off v ?_
  rintro ⟨s,k⟩
  exact e ⟨s,number_inj k⟩

theorem compare_raw (hw : Budget w D) (hβ : 1 ≤ β) (a : Frame w t U)
    (b : Frame w t V) (μ : ℝ) (f : Bnd (F L) 1) (h : K ≤ L) :
    |(∑ i, weight (ham K w t μ) U β i * ev (part L (extendWave (U i))) (F L)) -
      raw w t μ β V (F L)| ≤ error w t μ β U := by
  simp_rw [pad_part h]
  have x := heat_compare (grow_inj h) (same_ham h w t μ)
    a.1.1 (b.eigen μ) (ham_sym ..) β f
  exact x.trans (mul_le_mul (sqrt_le_sqrt (sub_le_sub (le_partition hw hβ b μ) le_rfl))
    (add_le_add (sqrt_le_sqrt (le_partition hw hβ a μ)) (sqrt_le_sqrt (le_partition hw hβ b μ)))
    (by positivity) (by positivity))

theorem simple_converge {f g : ℕ → ℝ} {B : ℝ} (h : ∀ i, f i ≤ B)
    (p : Tendsto g atTop (𝓝 0)) (e : ∀ i, 0 ≤ g i)
    (m : ∀ i j, i ≤ j → f i ≤ f j + g i) : ∃ u, Tendsto f atTop (𝓝 u) := by
  obtain ⟨v,q⟩ := almost_mono_limit (f:=fun i => f i-B)
    (fun i => by linarith only [h i]) p e (fun i j l => by linarith only [m i j l])
  exact ⟨v+B,by simpa only [sub_add_cancel] using q.add_const B⟩

end Heat
end HH

/- Observed -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Heat
open Real

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ} {w : Edge X → ℝ}
    {t s μ ν β D : ℝ} {U : Op (Basis X K)} {V : Op (Basis X L)}
    [Nonempty X] {R : ∀ k, Op (Basis X k)}
    {F : ∀ k, Op (Basis X k)}
variable {G : ∀ k, Vec (Basis X k) → ℝ}

structure Compatible {X : Type} [Fintype X] [DecidableEq X]
    (F : ∀ k, Op (Basis X k)) (G : ∀ k, Vec (Basis X k) → ℝ) : Prop where
  bnd : ∀ k, Bnd (F k) 1
  mono : ∀ i j, i ≤ j → ∀ v, mass v = 1 → ev v (F i) ≤ ev (part j (extendWave v)) (F j)
  lim : ∀ i v, mass v = 1 →
    Tendsto (fun j => ev (part j (extendWave v)) (F j)) atTop (𝓝 (G i v))

structure SectorTest {X : Type} [Fintype X] [DecidableEq X]
    (F : ∀ k, Op (Basis X k)) (G : ∀ k, Vec (Basis X k) → ℝ) : Prop where
  bnd : ∀ k, Bnd (F k) 1
  mono : ∀ i j, i ≤ j → ∀ v, mass v = 1 → ∀ q, Sector v q →
    ev v (F i) ≤ ev (part j (extendWave v)) (F j)
  lim : ∀ i v, mass v = 1 → ∀ q, Sector v q →
    Tendsto (fun j => ev (part j (extendWave v)) (F j)) atTop (𝓝 (G i v))

theorem raw_limit (hw : Budget w D) (hβ : 1 ≤ β) (a : ∀ k, Frame w t (R k))
    (μ : ℝ) (g : SectorTest F G) :
    ∃ x, Tendsto (fun i => raw w t μ β (R i) (F i)) atTop (𝓝 x) := by
  apply simple_converge (fun i => raw_le (F:=F) hw hβ (a i) μ (g.bnd i))
    (error_limit hw hβ a μ) (fun i => error_nonneg ..)
  intro i j h
  refine le_trans (sum_le_sum (s:=univ) (fun s _ => mul_le_mul_of_nonneg_left
    (g.mono i j h _ ((a i).norm s) _ ((a i).2 s)) (weight_pos (ham i w t μ) (R i) β s).le)) ?_
  exact sub_le_iff_le_add'.mp (abs_le.mp (compare_raw (F:=F) hw hβ (a i) (a j) μ (g.bnd j) h)).2

theorem raw_observed (hw : Budget w D) (hβ : 1 ≤ β) (a : ∀ k, Frame w t (R k))
    (μ : ℝ) (g : SectorTest F G) {x : ℝ}
    (p : Tendsto (fun i => raw w t μ β (R i) (F i)) atTop (𝓝 x))
    (u : Frame w t U) :
    |(∑ i, weight (ham K w t μ) U β i * G K (U i)) - x| ≤ error w t μ β U := by
  have z : Tendsto (fun j => ∑ i, weight (ham K w t μ) U β i *
      ev (part j (extendWave (U i))) (F j)) atTop
      (𝓝 (∑ i, weight (ham K w t μ) U β i * G K (U i))) :=
    tendsto_finsetSum _ fun i _ => (g.lim K _ (u.norm i) _ (u.2 i)).const_mul _
  apply le_of_tendsto (z.sub p).abs
  filter_upwards [eventually_ge_atTop K] with j h
  exact compare_raw (F:=F) hw hβ u (a j) μ (g.bnd j) h

theorem observed_sector (hw : Budget w D) (hβ : 1 ≤ β) (μ : ℝ) (g : SectorTest F G) :
    ∃ v : ℝ, ∀ R : ∀ i, Op (Basis X i), (∀ i, Frame w t (R i)) →
      Tendsto (fun i => average (ham i w t μ) (R i) β (fun s => G i (R i s))) atTop (𝓝 v) ∧
      Tendsto (fun i => average (ham i w t μ) (R i) β (fun s => ev (R i s) (F i))) atTop (𝓝 v) := by
  choose R a using fun i => exists_frame i w t
  obtain ⟨x,p⟩ := raw_limit hw hβ a μ g
  refine ⟨x/partition w t μ β,?_⟩
  intro S b
  have lim (U : ∀ i, Op (Basis X i)) (d : ∀ i, Frame w t (U i)) {v : ℝ}
      (l : Tendsto (fun i => raw w t μ β (U i) (F i)) atTop (𝓝 v)) :
      Tendsto (fun i => ∑ s, weight (ham i w t μ) (S i) β s * G i (S i s)) atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun i => raw_observed hw hβ d μ g l (b i))
      (error_limit hw hβ b μ)
  obtain ⟨y,h⟩ := raw_limit hw hβ b μ g
  have e := tendsto_nhds_unique (lim R a p) (lim S b h)
  subst y
  have z := partition_limit hw hβ b μ
  have q := (partition_pos hw t μ hβ).ne'
  simp only [average,prob,div_mul_eq_mul_div,← Finset.sum_div]
  exact ⟨(lim R a p).div z q,h.div z q⟩
theorem observed (hw : Budget w D) (hβ : 1 ≤ β) (μ : ℝ) (g : Compatible F G) :
    ∃ v : ℝ, ∀ R : ∀ i, Op (Basis X i), (∀ i, Frame w t (R i)) →
      Tendsto (fun i => average (ham i w t μ) (R i) β (fun s => G i (R i s))) atTop (𝓝 v) ∧
      Tendsto (fun i => average (ham i w t μ) (R i) β (fun s => ev (R i s) (F i))) atTop (𝓝 v) :=
  observed_sector (t:=t) hw hβ μ (F:=F) ⟨g.bnd,fun i j h v m _ _ => g.mono i j h v m,
    fun i v m _ _ => g.lim i v m⟩

end Heat
end HH
