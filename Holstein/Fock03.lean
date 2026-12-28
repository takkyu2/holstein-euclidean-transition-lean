module

public import Holstein.Fock02

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- Spectral -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Mirror

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem spectral {A : Op Y} (h : Aᵀ = A) :
    ∃ (U : Op Y) (v : Y → ℝ), Uᵀ*U = 1 ∧ U*Uᵀ = 1 ∧ A = U*diagonal v*Uᵀ := by
  have k : A.IsHermitian := by rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,h]
  refine ⟨k.eigenvectorUnitary,k.eigenvalues,?_,?_,?_⟩
  · simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self k.eigenvectorUnitary
  · have e := Unitary.coe_mul_star_self k.eigenvectorUnitary
    rw [Unitary.coe_star,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at e
    exact e
  · simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
      k.spectral_theorem

end Mirror
end HH

/- Mirror -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Mirror

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def flatten (C : Op Y) : Vec (Y × Y) := fun x => C x.1 x.2

omit [DecidableEq Y] in
theorem flatten_mean (e : Y → ℝ) (C : Op Y) :
    mean (flatten C) (fun x => e x.1 + e x.2) =
    (∑ i, e i*(C*Cᵀ) i i) + (∑ i, e i*(Cᵀ*C) i i) := by
  simp only [mean,flatten,Fintype.sum_prod_type,add_mul,sum_add_distrib,
    Matrix.mul_apply,transpose_apply,Finset.mul_sum,sq]
  rw [sum_comm (f:=fun i j => e j * (C i j * C i j))]

end Mirror
end HH

/- Halves -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Mirror

abbrev Half (I : Type) (K : ℕ) := I → Ion K
abbrev Twins (I : Type) (K : ℕ) := Half I K × Half I K

def sew (I : Type) (K : ℕ) : Twins I K ≃ Basis I K where
  toFun x i := if i.1 then flip (x.2 i.2) else x.1 i.2
  invFun s := (fun i => s (false,i),fun i => flip (s (true,i)))
  left_inv x := by ext <;> simp
  right_inv s := by funext ⟨a,i⟩; cases a <;> simp

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

omit [Fintype I] [DecidableEq I] in
@[simp] theorem sew_left (x : Twins I K) (i : I) : sew I K x (false,i) = x.1 i := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem sew_right (x : Twins I K) (i : I) : sew I K x (true,i) = flip (x.2 i) := rfl

def normSign (x : Twins I K) := ∏ i, phase (x.2 i)
def toTwin (u : Vec (Basis I K)) (x : Twins I K) := normSign x * u (sew I K x)
def toFull (v : Vec (Twins I K)) (s : Basis I K) :=
  normSign ((sew I K).symm s) * v ((sew I K).symm s)
def mirrored (A : Op (Basis I K)) : Op (Twins I K) :=
  of fun x y => normSign x * normSign y * A (sew I K x) (sew I K y)

def Q (x : Half I K) := ∑ i, charge (x i)
def E (x : Half I K) := ∑ i, atom (x i)

omit [DecidableEq I] in
theorem normSign_sq (x : Twins I K) : normSign x ^ 2 = 1 := by
  simp only [normSign,← prod_pow,phase_square,prod_const_one]

omit [DecidableEq I] in
theorem twins_back (v : Vec (Twins I K)) : toTwin (toFull v) = v := by
  funext x
  rw [toTwin,toFull,Equiv.symm_apply_apply,← mul_assoc,← sq,normSign_sq,one_mul]

omit [DecidableEq I] in
theorem twin_total (x : Twins I K) : total (sew I K x) = Q x.1 - Q x.2 := by
  rw [total,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Q,sew_left,sew_right,charge_flip,sum_neg_distrib]
  ring

omit [DecidableEq I] in
theorem twin_energy (x : Twins I K) : energy (sew I K x) = E x.1 + E x.2 := by
  rw [energy,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [E,sew_left,sew_right,cost_flip,add_comm]

theorem twin_mean (u : Vec (Basis I K)) (f : Basis I K → ℝ) :
    mean (toTwin u) (fun x => f (sew I K x)) = mean u f := by
  simp only [mean,toTwin,mul_pow,normSign_sq,one_mul]
  exact Equiv.sum_comp (sew I K) (fun s => f s * u s^2)

theorem twin_ev (u : Vec (Basis I K)) (A : Op (Basis I K)) :
    ev (toTwin u) (mirrored A) = ev u A := by
  let f := fun (s t : Basis I K) => u s * (A s t * u t)
  have e : ev u A = ∑ x, ∑ y, f (sew I K x) (sew I K y) := by
    rw [ev,dotProduct,← Equiv.sum_comp (sew I K)]
    refine sum_congr rfl fun x _ => ?_
    rw [mulVec,dotProduct,Finset.mul_sum]
    exact (Equiv.sum_comp (sew I K) (f (sew I K x))).symm
  rw [e,ev,dotProduct]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [mirrored,toTwin,of_apply,f]
  rw [show normSign x * u (sew I K x) * (normSign x * normSign y *
      A (sew I K x) (sew I K y) * (normSign y * u (sew I K y))) =
      normSign x^2 * normSign y^2 * (u (sew I K x) *
        (A (sew I K x) (sew I K y) * u (sew I K y))) by ring,
    normSign_sq,normSign_sq,one_mul,one_mul]

end Mirror
end HH

/- Transfer -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Mirror

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def tail (i : I) (x : Half I K) := ∏ k, if rank i < rank k then sign (x k).1.1 else 1

def halfOp (i : I) (A : Op (Ion K)) : Op (Half I K) :=
  of fun x y => if Function.update x i (y i) = y then tail i x * A (x i) (y i) else 0

omit [Fintype I] in
theorem sewn_put (x y : Twins I K) (i j : I) :
    put (i,j) (sew I K x) (view (i,j) (sew I K y)) =
      sew I K (Function.update x.1 i (y.1 i),Function.update x.2 j (y.2 j)) := by
  funext ⟨a,k⟩
  cases a
  · by_cases h : k = i
    · subst k;simp [put,left,right,view]
    · simp [put,left,right,view,h]
  · by_cases h : k = j
    · subst k;simp [put,left,right,view]
    · simp [put,left,right,view,h]

omit [DecidableEq I] in
theorem sewn_string (x : Twins I K) (i j : I) :
    string (i,j) (sew I K x) = tail i x.1 * tail j x.2 := rfl

theorem sewn_phase (x y : Twins I K) (j : I) (h : Function.update x.2 j (y.2 j) = y.2) :
    normSign x * normSign y = phase (x.2 j)*phase (y.2 j) := by
  rw [normSign,normSign,← prod_mul_distrib,prod_eq_single j]
  · intro k _ hk
    have d : x.2 k = y.2 k := by
      have e := congrFun h k
      rwa [Function.update_of_ne hk] at e
    rw [d,← sq,phase_square]
  · simp

def linkedOp (i j : I) (A : Op (Duo K)) : Op (Twins I K) :=
  of fun x y => if Function.update x.1 i (y.1 i) = y.1 ∧
      Function.update x.2 j (y.2 j) = y.2 then
    (tail i x.1 * tail j x.2) * A (x.1 i,x.2 j) (y.1 i,y.2 j) else 0

theorem mirrored_bond (i j : I) (A : Op (Duo K)) :
    mirrored (JW (i,j) A) = linkedOp i j (turn A) := by
  ext x y
  rw [mirrored,of_apply,JW,diagonal_mul,bond,embed,of_apply,sewn_put,sewn_string,linkedOp,of_apply]
  simp only [(sew I K).injective.eq_iff,Prod.ext_iff]
  split
  next h =>
    rw [sewn_phase x y j h.2]
    simp only [turn,of_apply,view,left,right,sew_left,sew_right]
    ring
  next => simp

theorem linked_tensor (i j : I) (A : Op (Ion K)) :
    linkedOp i j (tensor A A) = tensor (halfOp i A) (halfOp j A) := by
  ext x y
  simp only [linkedOp,tensor,halfOp,of_apply]
  by_cases h : Function.update x.1 i (y.1 i) = y.1 <;>
    by_cases e : Function.update x.2 j (y.2 j) = y.2 <;> simp [h,e]
  ring

theorem mirrored_edge (i j : I) (K : ℕ) :
    mirrored (JW (i,j) (hop K)) = ∑ u : Bool,
      (tensor (halfOp i (creation K u)) (halfOp j (creation K u)) +
      tensor (halfOp i (creation K u)ᵀ) (halfOp j (creation K u)ᵀ)) := by
  rw [mirrored_bond,turn_hop]
  simp_rw [← linked_tensor]
  ext x y
  simp only [linkedOp,of_apply,Matrix.sum_apply,Matrix.add_apply]
  split <;> simp [mul_add]

end Mirror
end HH

/- Balance -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Mirror

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}
    {w : Edge I → ℝ} {d t : ℝ} {u : Vec (Basis I K)}

theorem mirrored_kinetic (w : Edge I → ℝ) (K : ℕ) :
    mirrored (kinetic K w) = ∑ i, ∑ j, w (i,j) • mirrored (JW (i,j) (hop K)) := by
  ext x y
  simp only [mirrored,of_apply,kinetic,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem energy_mirror (w : Edge I → ℝ) (t : ℝ) (u : Vec (Basis I K)) :
    ev u (ham K w t 0) = mean (toTwin u) (fun x => E x.1 + E x.2) -
      t * ev (toTwin u) (mirrored (kinetic K w)) := by
  simp only [ham,sub_zero,zero_smul,ev_sub,ev_smul,twin_ev,mean_diag]
  have g := twin_mean u energy
  simp only [twin_energy] at g
  rw [g]

variable [Nonempty I]

end Mirror
end HH

/- Sectors -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K : ℕ} {d : ℝ} {u : Vec (Basis X K)} {w : Edge X → ℝ}

theorem occupied {Y : Type} [Fintype Y] {u : Vec Y} (h : mass u = 1) :
    ∃ s, u s ≠ 0 := by
  by_contra! hn
  simp [mass,hn] at h

theorem sector_total (h : mass u = 1) (g : Sector u d) :
    ev u (diagonal total) = (2*size X)*d := by
  rw [mean_diag,← mean_const h ((2*size X)*d),mean,mean]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : u s = 0
  · simp [hs]
  rw [density_total,g _ hs]

omit [Nonempty X] in
theorem ham_sym (K : ℕ) (w : Edge X → ℝ) (t μ : ℝ) : (ham K w t μ)ᵀ = ham K w t μ := by
  simp only [ham,transpose_sub,transpose_smul,diagonal_transpose,kinetic_T]

theorem ham_between {s r : Basis X K} (hd : density s ≠ density r) (w : Edge X → ℝ) (t μ : ℝ) :
    ham K w t μ s r = 0 := by
  have h : s ≠ r := fun e => hd (congrArg density e)
  have hh (e : Edge X) : JW e (hop K) s r = 0 := by
    by_contra hn
    have p := total_hop hn
    rw [density_total,density_total] at p
    exact hd (mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) (size_pos X)).ne' p)
  simp [ham,h,kinetic,Matrix.sum_apply,hh]

theorem sector_min (K : ℕ) (w : Edge X → ℝ) (t μ : ℝ) :
    ∃ (u : Vec (Basis X K)) (d : ℝ), mass u = 1 ∧ Sector u d ∧
      ev u (ham K w t μ) = bottom (ham K w t μ) := by
  classical
  let A := ham K w t μ
  let u := winner A
  have hu : MinVec A u := wins A
  obtain ⟨i,hi⟩ := occupied hu.1
  let v := fun s => if density s = density i then u s else 0
  have hv : 0 < mass v := by
    have g := single_le_sum (f:=fun s => v s ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact lt_of_lt_of_le (by simpa [v] using sq_pos_of_ne_zero hi) g
  have he : ev v A = ev u A * mass v := by
    have e : v ⬝ᵥ u = mass v := by
      rw [dotProduct,mass]
      exact sum_congr rfl fun s _ => by unfold v;split <;> simp [sq]
    rw [← e,← hu.stationary (ham_sym ..),ev,dotProduct,dotProduct]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : density s = density i
    · rw [mulVec,mulVec,dotProduct,dotProduct]
      refine congrArg (v s * ·) (sum_congr rfl fun r _ => ?_)
      by_cases g : density r = density i
      · simp [v,g]
      have hg : density s ≠ density r := fun he => g (he.symm.trans h)
      rw [show A s r = 0 from ham_between hg ..,zero_mul,zero_mul]
    · simp [v,h]
  have hn := normalize v hv
  refine ⟨(len v)⁻¹ • v,density i,hn,?_,?_⟩
  · intro s hs
    by_contra h
    simp [v,h] at hs
  · rw [ev_scale,he,mul_left_comm]
    rw [mass_scale] at hn
    rw [hn,mul_one];rfl

end HH

/- Pad -/
open Finset Filter Topology
namespace HH

open Matrix

def widen {K L : ℕ} (h : K ≤ L) (x : Ion K) : Ion L :=
  (x.1,Fin.castLE (Nat.succ_le_succ h) x.2)
def grow {X : Type} {K L : ℕ} (h : K ≤ L) (s : Basis X K) : Basis X L := widen h ∘ s

variable {X : Type} {K L : ℕ}

theorem widen_inj (h : K ≤ L) : Function.Injective (widen h) := by
  intro a b he
  exact Prod.ext (congrArg (@Prod.fst Label (Ph L)) he)
    (Fin.castLE_injective (Nat.succ_le_succ h) (congrArg Prod.snd he))

theorem grow_inj (h : K ≤ L) : Function.Injective (grow (X:=X) h) :=
  fun _ _ e => funext fun i => widen_inj h (congrFun e i)

theorem number_inj : Function.Injective (number (X:=X) (K:=K)) :=
  fun _ _ e => funext fun i => Prod.ext (congrArg (@Prod.fst Label ℕ) (congrFun e i))
    (Fin.ext (congrArg Prod.snd (congrFun e i)))

theorem number_grow (h : K ≤ L) (s : Basis X K) : number (grow h s) = number s := rfl

theorem small_inside (h : K ≤ L) (s : Basis X L) (g : ∀ i, (s i).2.val ≤ K) :
    s ∈ Set.range (grow h) :=
  ⟨fun i => ((s i).1,⟨(s i).2.val,Nat.lt_succ_of_le (g i)⟩),rfl⟩

theorem outside (h : K ≤ L) (s : Basis X L) (g : s ∉ Set.range (grow h)) :
    ∃ i, K < (s i).2.val := by
  by_contra! he
  exact g (small_inside h s he)

variable {Y Z : Type} {e : Y → Z}

theorem spread_on (he : Function.Injective e) (v : Vec Y) (y : Y) :
    spread e v (e y) = v y := he.extend_apply _ _ _

theorem spread_off (v : Vec Y) {z : Z} (h : z ∉ Set.range e) : spread e v z = 0 :=
  Function.extend_apply' v _ _ h

variable [Fintype Y] [Fintype Z]

theorem spread_dot (he : Function.Injective e) (v : Vec Y) (u : Vec Z) :
    spread e v ⬝ᵥ u = v ⬝ᵥ (u ∘ e) := by
  symm
  exact Fintype.sum_of_injective e he _ _ (fun _ h => by rw [spread_off v h,zero_mul])
    (fun i => by rw [spread_on he];rfl)

theorem spread_mass (he : Function.Injective e) (v : Vec Y) :
    mass (spread e v) = mass v := by
  rw [mass_dot,spread_dot he,show spread e v ∘ e = v from funext (spread_on he v),← mass_dot]

theorem spread_mul (he : Function.Injective e) {A : Op Y} {B : Op Z}
    (h : ∀ i j, B (e i) (e j) = A i j) (v : Vec Y) :
    (B *ᵥ spread e v) ∘ e = A *ᵥ v := by
  funext i
  rw [Function.comp_apply,mulVec,mulVec,dotProduct,dotProduct]
  symm
  exact Fintype.sum_of_injective e he _ _ (fun _ g => by rw [spread_off v g,mul_zero])
    (fun j => by rw [spread_on he,h])

theorem spread_ev (he : Function.Injective e) {A : Op Y} {B : Op Z}
    (h : ∀ i j, B (e i) (e j) = A i j) (v : Vec Y) :
    ev (spread e v) B = ev v A := by rw [ev,spread_dot he,spread_mul he h];rfl

theorem restrict_mass (he : Function.Injective e) (v : Vec Z) :
    mass (v ∘ e) ≤ mass v := by
  classical
  unfold mass
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun z => v z ^ 2)
    (subset_univ (univ.image e)) (fun z _ _ => sq_nonneg _)
  rw [sum_image he.injOn] at h
  exact h

theorem mass_out (he : Function.Injective e) (v : Vec Z) :
    mass (v - spread e (v ∘ e)) = mass v - mass (v ∘ e) := by
  rw [mass_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,spread_dot he,
    ← mass_dot (spread e _),spread_mass he,dotProduct_comm v (spread e _),spread_dot he,mass_dot,mass_dot]
  ring

end HH

/- Restriction -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def wideDuo (h : K ≤ L) (x : Duo K) : Duo L := (widen h x.1,widen h x.2)

theorem same_ionize (h : K ≤ L) (s u : Bool) (x y : Ion K) :
    ionize L s u (widen h x) (widen h y) = ionize K s u x y := rfl

theorem same_hop (h : K ≤ L) (x y : Duo K) :
    hop L (wideDuo h x) (wideDuo h y) = hop K x y := by
  simp only [hop,channel,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,tensor,of_apply,
    transpose_apply,wideDuo,same_ionize]

omit [Fintype X] in
theorem same_update (h : K ≤ L) (x : Site X) (s : Basis X K) (a : Ion K) :
    Function.update (grow h s) x (widen h a) = grow h (Function.update s x a) := by
  funext y
  by_cases e : y = x <;> simp [grow,e]

omit [Fintype X] in
theorem same_put (h : K ≤ L) (e : Edge X) (s t : Basis X K) :
    put e (grow h s) (view e (grow h t)) = grow h (put e s (view e t)) := by
  change Function.update (Function.update (grow h s) (left e) (widen h (t (left e))))
    (right e) (widen h (t (right e))) = _
  rw [same_update,same_update];rfl

theorem same_JW (h : K ≤ L) (e : Edge X) (s t : Basis X K) :
    JW e (hop L) (grow h s) (grow h t) = JW e (hop K) s t := by
  simp only [JW,diagonal_mul,bond,embed,of_apply,same_put,(grow_inj h).eq_iff]
  have hv (x : Basis X K) : view e (grow h x) = wideDuo h (view e x) := rfl
  rw [hv,hv,same_hop]
  rfl

theorem same_kinetic (h : K ≤ L) (w : Edge X → ℝ) (s t : Basis X K) :
    kinetic L w (grow h s) (grow h t) = kinetic K w s t := by
  simp only [kinetic,Matrix.sum_apply,Matrix.smul_apply,same_JW]

theorem same_ham (h : K ≤ L) (w : Edge X → ℝ) (t μ : ℝ) (s r : Basis X K) :
    ham L w t μ (grow h s) (grow h r) = ham K w t μ s r := by
  simp only [ham,Matrix.sub_apply,Matrix.smul_apply,diagonal_apply,(grow_inj h).eq_iff,same_kinetic]
  rfl

theorem same_pair (h : K ≤ L) (x : Site X) (s r : Basis X K) :
    loc x (pairOp L) (grow h s) (grow h r) = loc x (pairOp K) s r := by
  have e : Function.update (grow h s) x (grow h r x) = grow h (Function.update s x (r x)) :=
    same_update h x s (r x)
  simp only [loc,embed,of_apply,e,(grow_inj h).eq_iff]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem part_grow (h : K ≤ L) (v : Wave X) : part L v ∘ grow h = part K v := rfl

theorem bottom_anti (w : Edge X → ℝ) (t μ : ℝ) :
    Antitone (fun K => bottom (ham K w t μ)) := by
  intro K L h
  let v := winner (ham K w t μ)
  have hv : mass (spread (grow h) v) = 1 := (spread_mass (grow_inj h) v).trans (wins _).1
  exact ((wins (ham L w t μ)).2 _ hv).trans_eq (spread_ev (grow_inj h) (same_ham h w t μ) v)

end HH

/- FiniteEnergy -/
open Finset Filter Topology
namespace HH

open Matrix

def allowance (X : Type) [Fintype X] (D t μ : ℝ) := (8*D*|t| + |μ|)*vol X
def remainder (K : ℕ) {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t μ : ℝ) :=
  t • kinetic K w + μ • diagonal total

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}

theorem vol_pos (X : Type) [Fintype X] [Nonempty X] : 0 < vol X :=
  mul_pos (by norm_num) (size_pos _)

theorem energy_sum (K : ℕ) (w : Edge X → ℝ) (t μ : ℝ) :
    ham K w t μ = diagonal energy - remainder K w t μ := by
  rw [ham,remainder,sub_sub]

theorem control (hw : Budget w D) (K : ℕ) (t μ : ℝ) :
    Bnd (remainder K w t μ) (allowance X D t μ) := by
  have a : Bnd (kinetic K w) (16 * D * size X) := by
    refine (Bnd.sum (s:=univ) (fun e _ => ((hop_bound K).JW' e).smul (w e))).mono ?_
    simp only [abs_of_nonneg (hw.2.1.1 _),← Finset.sum_mul]
    linarith [hw.2.1.total]
  have b : Bnd (diagonal (total : Basis X K → ℝ)) (2*size X) := by
    refine Bnd.diag (mul_nonneg (by norm_num) (size_nn _)) fun s => ?_
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => (1:ℝ))
      (fun _ _ => charge_box _)).trans_eq (by rw [sum_const_univ,size_sites,mul_one]))
  exact ((a.smul t).add (b.smul μ)).mono (by unfold allowance vol; exact le_of_eq (by ring))

theorem atom_control (hw : Budget w D) (hu : mass u = 1) (t μ : ℝ) :
    |cost u - ev u (ham K w t μ)| ≤ allowance X D t μ := by
  rw [energy_sum,ev_sub,cost,sub_sub_cancel]
  simpa [hu] using (control hw K t μ).expect u

theorem bottom_range (hw : Budget w D) (K : ℕ) (t μ : ℝ) :
    |bottom (ham K w t μ)| ≤ allowance X D t μ := by
  let A := ham K w t μ
  have a := atom_control hw (wins A).1 t μ
  have p : Box (fun _ : Site X => (0:ℝ)) := fun _ => by simp
  have b := atom_control hw (trial_mass K p) t μ
  rw [trial_cost K p] at b
  have y := (wins A).2 _ (trial_mass K p)
  unfold bottom
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).2,cost_nonneg (winner A)],
    by linarith only [y,(abs_le.mp b).1]⟩

theorem minimum_cost (hw : Budget w D) (hu : mass u = 1)
    (he : ev u (ham K w t μ) = bottom (ham K w t μ)) : cost u ≤ 2*allowance X D t μ := by
  linarith only [(abs_le.mp (atom_control hw hu t μ)).2,he,(abs_le.mp (bottom_range hw K t μ)).2]

theorem bottom_lower (hw : Budget w D) (t μ : ℝ) :
    BddBelow (Set.range fun K => bottom (ham K w t μ)) := by
  refine ⟨-allowance X D t μ,?_⟩
  rintro _ ⟨K,rfl⟩
  exact (abs_le.mp (bottom_range hw K t μ)).1

theorem groundE_eq (w : Edge X → ℝ) (t μ : ℝ) :
    groundE w t μ = ⨅ K : ℕ, bottom (ham K w t μ) := by
  apply congrArg (fun f : ℕ → ℝ => ⨅ K, f K)
  funext K
  have h : IsLeast {e : ℝ | ∃ u : Vec (Basis X K), mass u = 1 ∧ ev u (ham K w t μ) = e}
      (bottom (ham K w t μ)) := by
    refine ⟨⟨winner _,(wins _).1,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (wins _).2 v hv
  exact h.csInf_eq

theorem bottom_limit (hw : Budget w D) (t μ : ℝ) :
    Tendsto (fun K => bottom (ham K w t μ)) atTop (𝓝 (groundE w t μ)) := by
  rw [groundE_eq]
  exact tendsto_atTop_ciInf (bottom_anti w t μ) (bottom_lower hw t μ)

theorem groundE_range (hw : Budget w D) (t μ : ℝ) :
    |groundE w t μ| ≤ allowance X D t μ :=
  le_of_tendsto ((bottom_limit hw t μ).abs) (Eventually.of_forall fun K => bottom_range hw K t μ)

theorem ray_lower (hw : Budget w D) (t μ : ℝ) (u : Vec (Basis X K)) :
    groundE w t μ * mass u ≤ ev u (ham K w t μ) := by
  rw [groundE_eq]
  exact (mul_le_mul_of_nonneg_right (ciInf_le (bottom_lower hw t μ) K) (mass_nonneg u)).trans
    ((wins _).ray u)

end HH

/- Tails -/
open Finset Filter Topology
namespace HH

open Matrix

variable {Y : Type} [Fintype Y] {c : ℝ} {A : Op Y} {v v' : Vec Y}

theorem len_small (h : mass v ≤ 1) : len v ≤ 1 :=
  le_of_sq_le_sq (by rw [len_sq]; simpa using h) zero_le_one

theorem Bnd.diff (b : Bnd A c) (h : mass v ≤ 1) (h' : mass v' ≤ 1) :
    |ev v A - ev v' A| ≤ 2*c*len (v-v') := by
  have e : ev v A - ev v' A = (v-v') ⬝ᵥ (A *ᵥ v) + v' ⬝ᵥ (A *ᵥ (v-v')) := by
    rw [ev,ev,sub_dotProduct,mulVec_sub,dotProduct_sub];ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b.test _ _) (b.test _ _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (len_small h) (mul_nonneg b.1 (len_nonneg (v-v'))),
    mul_le_mul_of_nonneg_left (len_small h') (mul_nonneg b.1 (len_nonneg (v-v')))]

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}

omit [DecidableEq X] in
theorem atom_total_nn (s : Basis X K) : 0 ≤ energy s :=
  sum_nonneg fun _ _ => atom_nonneg _

omit [DecidableEq X] in
theorem tail_energy (h : K ≤ L) {s : Basis X L} (g : s ∉ Set.range (grow h)) :
    (K:ℝ)+1 ≤ energy s := by
  obtain ⟨i,hi⟩ := outside h s g
  have ha : (K:ℝ)+1 ≤ (s i).2.val := by exact_mod_cast Nat.succ_le_iff.mpr hi
  refine le_trans (b:=atom (s i)) ?_ (single_le_sum (f:=fun j => atom (s j))
    (fun _ _ => atom_nonneg _) (mem_univ i))
  unfold atom;split <;> linarith

theorem tail_mass (h : K ≤ L) (u : Vec (Basis X L)) :
    mass u - mass (u ∘ grow h) ≤ cost u / ((K:ℝ)+1) := by
  rw [← mass_out (grow_inj h),le_div_iff₀ (by positivity),cost_formula,mass,sum_mul]
  refine sum_le_sum fun s _ => ?_
  by_cases e : s ∈ Set.range (grow h)
  · obtain ⟨s,rfl⟩ := e
    rw [Pi.sub_apply,spread_on (grow_inj h),Function.comp_apply,sub_self,zero_pow
      (by norm_num : 2 ≠ 0),zero_mul]
    exact mul_nonneg (sq_nonneg _) (atom_total_nn _)
  rw [Pi.sub_apply,spread_off _ e,sub_zero]
  exact mul_le_mul_of_nonneg_left (tail_energy h e) (sq_nonneg _)

theorem smaller_cost (h : K ≤ L) (u : Vec (Basis X L)) : cost (u ∘ grow h) ≤ cost u := by
  have eq : cost (u ∘ grow h) = ∑ s ∈ univ.image (grow h), (u s)^2 * energy s := by
    rw [sum_image (grow_inj h).injOn,cost_formula];rfl
  rw [eq,cost_formula]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (atom_total_nn _))

theorem smaller_energy_of_cost (hw : Budget w D) (h : K ≤ L) {v : Vec (Basis X L)}
    (hu : mass v = 1) {C : ℝ} (he : cost v ≤ C) :
    ev (v ∘ grow h) (ham K w t μ) ≤ ev v (ham L w t μ) + 2*allowance X D t μ *
      Real.sqrt (C/((K:ℝ)+1)) := by
  let r := spread (grow h) (v ∘ grow h)
  have hr : mass r ≤ 1 := (spread_mass (grow_inj h) _).trans_le
    ((restrict_mass (grow_inj h) v).trans_eq hu)
  have g := (control hw L t μ).diff hu.le hr
  have e : ev r (remainder L w t μ) = ev (v ∘ grow h) (remainder K w t μ) := by
    apply spread_ev (grow_inj h)
    intro i j
    simp only [remainder,Matrix.add_apply,Matrix.smul_apply,same_kinetic,diagonal_apply,
      (grow_inj h).eq_iff]
    rfl
  have a : len (v-r) ≤ Real.sqrt (C/((K:ℝ)+1)) := by
    apply Real.sqrt_le_sqrt
    rw [mass_out (grow_inj h)]
    exact (tail_mass h v).trans (div_le_div_of_nonneg_right
      he (by positivity))
  rw [e] at g
  rw [energy_sum,ev_sub,← cost,energy_sum,ev_sub,← cost]
  have y := (control hw L t μ).1
  linarith only [(abs_le.mp g).2,smaller_cost h v,
    mul_le_mul_of_nonneg_left a (show 0 ≤ 2*allowance X D t μ by linarith)]

theorem smaller_energy (hw : Budget w D) (h : K ≤ L) {v : Vec (Basis X L)}
    (hu : mass v = 1) (he : ev v (ham L w t μ) = bottom (ham L w t μ)) :
    ev (v ∘ grow h) (ham K w t μ) ≤ bottom (ham L w t μ) + 2*allowance X D t μ *
      Real.sqrt (2*allowance X D t μ/((K:ℝ)+1)) := by
  have a := smaller_energy_of_cost (t:=t) (μ:=μ) hw h hu (minimum_cost hw hu he)
  rwa [he] at a

end HH

/- Extraction -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {w : Edge X → ℝ} {t μ D : ℝ} {u : Vec (Basis X K)} {ψ : Wave X}
    {v : ∀ n, Vec (Basis X n)} {φ : ℕ → ℕ}

theorem mass_box {Y : Type} [Fintype Y] {u : Vec Y} (h : mass u = 1) : Box u := by
  intro i
  have v : u i ^ 2 ≤ mass u := single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)
  exact abs_le_of_sq_le_sq (by linarith only [v,h]) zero_le_one

theorem extend_box (hu : mass u = 1) : Box (extendWave u) := by
  intro s
  by_cases h : s ∈ Set.range (number (X:=X) (K:=K))
  · obtain ⟨i,rfl⟩ := h
    rw [extendWave,spread_on number_inj]
    exact mass_box hu i
  rw [extendWave,spread_off _ h,abs_zero]
  exact zero_le_one

omit [Fintype X] [DecidableEq X] in
theorem partial_extend (h : K ≤ L) (u : Vec (Basis X L)) :
    part K (extendWave u) = u ∘ grow h := by
  funext s
  rw [part,extendWave,← number_grow h,spread_on number_inj];rfl

theorem extract_wave (hu : ∀ n, mass (v n) = 1) :
    ∃ ψ : Wave X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => extendWave (v (φ n))) atTop (𝓝 ψ) := by
  have c : IsCompact {p : Wave X | ∀ s, p s ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨a,_,f,hf,he⟩ := c.tendsto_subseq (x:=fun n => extendWave (v n))
    (fun n s => abs_le.mp (extend_box (hu n) s))
  exact ⟨a,f,hf,he⟩

omit [Fintype X] [DecidableEq X] in
theorem partial_limit {g : ℕ → Wave X} (h : Tendsto g atTop (𝓝 ψ)) (K : ℕ) :
    Tendsto (fun n => part K (g n)) atTop (𝓝 (part K ψ)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp h (number i)

theorem mass_limit {Y : Type} [Fintype Y] {g : ℕ → Vec Y} {v : Vec Y}
    (h : Tendsto g atTop (𝓝 v)) : Tendsto (fun n => mass (g n)) atTop (𝓝 (mass v)) :=
  tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp h i).pow 2

theorem ev_limit {Y : Type} [Fintype Y] {g : ℕ → Vec Y} {v : Vec Y}
    (h : Tendsto g atTop (𝓝 v)) (A : Op Y) :
    Tendsto (fun n => ev (g n) A) atTop (𝓝 (ev v A)) := by
  have e := tendsto_pi_nhds.mp h
  simp only [ev,dotProduct,mulVec]
  exact tendsto_finsetSum _ fun i _ => (e i).mul
    (tendsto_finsetSum _ fun j _ => (e j).const_mul _)

theorem div_succ_limit (c : ℝ) :
    Tendsto (fun n : ℕ => c/((n:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem limit_full_of_cost {C : ℝ} (hu : ∀ K, mass (v K) = 1)
    (he : ∀ K, cost (v K) ≤ C)
    (hf : StrictMono φ) (hv : Tendsto (fun n => extendWave (v (φ n))) atTop (𝓝 ψ)) :
    Full ψ := by
  have h (K : ℕ) : 1-C/((K:ℝ)+1) ≤ mass (part K ψ) ∧ mass (part K ψ) ≤ 1 := by
    have g := mass_limit (partial_limit hv K)
    have a : ∀ᶠ n in atTop, 1-C/((K:ℝ)+1) ≤
        mass (part K (extendWave (v (φ n)))) ∧ mass (part K (extendWave (v (φ n)))) ≤ 1 := by
      filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop K)] with n hn
      rw [partial_extend hn]
      have b := (tail_mass hn (v (φ n))).trans (div_le_div_of_nonneg_right
        (he _) (by positivity))
      exact ⟨by linarith only [b,hu (φ n)],(restrict_mass (grow_inj hn) _).trans_eq (hu _)⟩
    exact ⟨ge_of_tendsto g (a.mono fun _ p => p.1),le_of_tendsto g (a.mono fun _ p => p.2)⟩
  have l := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (div_succ_limit C)
  rw [sub_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun i => (h i).1) (fun i => (h i).2)

theorem limit_full (hw : Budget w D) (hu : ∀ K, mass (v K) = 1)
    (he : ∀ K, ev (v K) (ham K w t μ) = bottom (ham K w t μ))
    (hf : StrictMono φ) (hv : Tendsto (fun n => extendWave (v (φ n))) atTop (𝓝 ψ)) :
    Full ψ :=
  limit_full_of_cost hu (fun i => minimum_cost hw (hu i) (he i)) hf hv

end HH
