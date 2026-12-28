module

public import Holstein.Fock01

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- Channels -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K : ℕ} {x y : Duo K}

def pairCharge (x : Duo K) := charge x.1 + charge x.2
theorem add_parts {a b : ℝ} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! h'
  exact h (by simp [h'.1,h'.2])

theorem ionize_ne {s u : Bool} {a b : Ion K} (h : ionize K s u a b ≠ 0) :
    a.1 = (true,u) ∧ b.1 = (false,s) := by
  simp only [ionize,tensor,of_apply,unitM] at h
  split at h
  · assumption
  · simp at h

private theorem directed_channel {s u : Bool} (h : channel K s u x y ≠ 0) :
    par x.1 = -par y.1 ∧ par x.2 = -par y.2 ∧ pairCharge x = pairCharge y := by
  rw [channel,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  rcases add_parts h with a|a
  · have b := right_ne_zero_of_mul a
    have l := ionize_ne (left_ne_zero_of_mul b)
    have r := ionize_ne (right_ne_zero_of_mul b)
    simp [par,pairCharge,charge,l.1,l.2,r.1,r.2,sign_not]
    simp [sign]
  · have b := right_ne_zero_of_mul a
    have l := ionize_ne (left_ne_zero_of_mul b)
    have r := ionize_ne (right_ne_zero_of_mul b)
    simp [par,pairCharge,charge,l.1,l.2,r.1,r.2,sign]

theorem hop_info (h : hop K x y ≠ 0) :
    par x.1 = -par y.1 ∧ par x.2 = -par y.2 ∧ pairCharge x = pairCharge y := by
  simp only [hop,Matrix.sum_apply,Matrix.add_apply,transpose_apply] at h
  obtain ⟨s,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  rcases add_parts h with a|a
  · exact directed_channel a
  · obtain ⟨l,r,q⟩ := directed_channel a
    exact ⟨by rw [l,neg_neg],by rw [r,neg_neg],q.symm⟩

end HH

/- String -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}
    {e f : Edge I} {s t : Conf I (Ion K)} {A B : Op (Duo K)}

theorem bond_ne (h : bond e A s t ≠ 0) : put e s (view e t) = t ∧ A (view e s) (view e t) ≠ 0 := by
  simp only [bond,embed,of_apply] at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (h rfl).elim

theorem JW_ne (h : JW e A s t ≠ 0) :
    put e s (view e t) = t ∧ A (view e s) (view e t) ≠ 0 := by
  rw [JW, diagonal_mul] at h
  exact bond_ne (right_ne_zero_of_mul h)

omit [DecidableEq I] in
theorem string_abs (e : Edge I) (s : Conf I (Ion K)) : |string e s| = 1 := by
  simp [string,abs_mul,Finset.abs_prod,apply_ite abs]

theorem string_put (e : Edge I) (s : Conf I (Ion K)) (a : Duo K) :
    string e (put e s a) = string e s := by
  unfold string
  congr 1 <;> refine prod_congr rfl fun i _ => ?_
  · by_cases h : i = e.1
    · simp [h]
    rw [put_off (x:=(false,i)) ⟨by simp [left,h],by simp [right]⟩]
  · by_cases h : i = e.2
    · simp [h]
    rw [put_off (x:=(true,i)) ⟨by simp [left],by simp [right,h]⟩]

theorem string_comm (e : Edge I) (A : Op (Duo K)) :
    diagonal (string e) * bond e A = bond e A * diagonal (string e) := by
  ext s t
  rw [diagonal_mul,mul_diagonal]
  by_cases h : bond e A s t = 0
  · simp [h]
  have w : string e t = string e s := ((bond_ne h).1 ▸ string_put e s (view e t))
  rw [w,mul_comm]

theorem JW_T (e : Edge I) (A : Op (Duo K)) : (JW e A)ᵀ = JW e Aᵀ := by
  simp only [JW,transpose_mul,bond_T,diagonal_transpose,string_comm]

theorem Bnd.JW' {c : ℝ} (h : Bnd A c) (e : Edge I) : Bnd (JW e A) c := by
  simpa only [one_mul,JW] using
    (Bnd.diag (d:=string e) zero_le_one (fun s => (string_abs e s).le)).mul (h.bond' e)

end HH

/- Rotation -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}
    {e f : Edge I} {s t : Basis I K} {A : Op (Duo K)}

theorem change_two {s t : Conf I (Ion K)} (e : Edge I)
    (h : put e s (view e t) = t) (F : Ion K → ℝ) :
    (∑ i, F (s i)) - ∑ i, F (t i) =
      (F (s (left e)) + F (s (right e))) - (F (t (left e)) + F (t (right e))) := by
  rw [← Finset.sum_sub_distrib]
  have w : ({left e,right e} : Finset (Site I)) ⊆ univ := subset_univ _
  rw [← sum_subset w]
  · rw [sum_pair (lr _ _)]
    ring
  · intro x _ hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    rw [← congrFun h x, put_off hx]
    simp

theorem total_hop (h : JW e (hop K) s t ≠ 0) : total s = total t := by
  have a := JW_ne h
  exact sub_eq_zero.mp ((change_two e a.1 charge).trans (sub_eq_zero.mpr (hop_info a.2).2.2))

theorem kinetic_T (K : ℕ) (w : Edge I → ℝ) : (kinetic K w)ᵀ = kinetic K w := by
  simp only [kinetic,transpose_sum,transpose_smul,JW_T,hop_T]

end HH

/- Volume -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] {w : Edge I → ℝ} {D c : ℝ} {K : ℕ}

theorem size_nn (I : Type) [Fintype I] : 0 ≤ size I := Nat.cast_nonneg _
theorem size_pos (I : Type) [Fintype I] [Nonempty I] : 0 < size I := by
  unfold size; positivity
theorem size_sites (I : Type) [Fintype I] : size (Site I) = 2 * size I := by
  simp [size,Site]

theorem Rows.total (r : Rows w D) : ∑ e, w e ≤ D * size I := by
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum (s:=univ) fun i _ => r.2.1 i).trans_eq (by simp [size,mul_comm])

variable [DecidableEq I]

def cost (u : Vec (Basis I K)) := ev u (diagonal energy)

theorem cost_formula (u : Vec (Basis I K)) :
    cost u = ∑ s, (u s)^2 * ∑ i, atom (s i) := by
  rw [cost,ev_diag]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem cost_nonneg (u : Vec (Basis I K)) : 0 ≤ cost u := by
  rw [cost_formula]
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => atom_nonneg _)

end HH

/- Rayleigh -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] {A : Op X} {u : Vec X}

def MinVec (A : Op X) (u : Vec X) : Prop :=
  mass u = 1 ∧ ∀ v, mass v = 1 → ev u A ≤ ev v A

theorem mass_scale (c : ℝ) (u : Vec X) : mass (c • u) = c^2 * mass u := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem ev_scale (c : ℝ) (u : Vec X) (A : Op X) : ev (c • u) A = c^2 * ev u A := by
  rw [ev,ev,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem normalize (u : Vec X) (h : 0 < mass u) : mass ((len u)⁻¹ • u) = 1 := by
  rw [mass_scale,inv_pow,len_sq,inv_mul_cancel₀ h.ne']

theorem MinVec.ray (m : MinVec A u) (v : Vec X) : ev u A * mass v ≤ ev v A := by
  rcases (mass_nonneg v).eq_or_lt with h|h
  · have a : v = 0 := dotProduct_self_eq_zero.mp ((mass_dot v).symm.trans h.symm)
    simp [a,ev,mass]
  have a := m.2 _ (normalize v h)
  rw [ev_scale,inv_pow,len_sq] at a
  rw [mul_comm]
  exact (le_inv_mul_iff₀ h).mp a

theorem MinVec.stationary (m : MinVec A u) (sym : Aᵀ = A) (v : Vec X) :
    v ⬝ᵥ (A *ᵥ u) = ev u A * (v ⬝ᵥ u) := by
  let a := ev v A - ev u A * mass v
  let b := v ⬝ᵥ (A *ᵥ u) - ev u A * (v ⬝ᵥ u)
  have w : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,dotProduct_comm]
  have g (x : ℝ) : 0 ≤ a * (x*x) + (2*b) * x + 0 := by
    have l := m.ray (u+x • v)
    unfold ev at l
    rw [mass_dot, mulVec_add,mulVec_smul] at l
    simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      w,dotProduct_comm u v,← mass_dot,m.1] at l
    unfold a b
    unfold ev
    linarith only [l]
  have f := discrim_le_zero g
  simp only [discrim,mul_zero,sub_zero] at f
  exact sub_eq_zero.mp (show b = 0 from by nlinarith)

theorem mass_basis [DecidableEq X] (i : X) : mass (Pi.single i 1) = 1 := by
  simp [mass,Pi.single_apply]

theorem ev_basis [DecidableEq X] (i : X) (A : Op X) : ev (Pi.single i 1) A = A i i := by
  simp [ev,dotProduct,Pi.single_apply]

theorem min_exists [Nonempty X] (A : Op X) : ∃ u, MinVec A u := by
  classical
  let S := {u : Vec X | mass u = 1}
  have c : IsCompact S := by
    refine (isCompact_pi_infinite (X:=fun _ : X => ℝ)
        (s:=fun _ => Set.Icc (-1) 1) (fun _ => isCompact_Icc)).of_isClosed_subset ?_ ?_
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).pow 2)) continuous_const
    · intro u hu i
      have a : (u i)^2 ≤ mass u :=
        single_le_sum (f:=fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [show mass u = 1 from hu] at a
      exact abs_le.mp (abs_le_of_sq_le_sq (by simpa using a) zero_le_one)
  have h : S.Nonempty := ⟨_,mass_basis (Classical.arbitrary X)⟩
  have b : Continuous (fun u => ev u A) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨u,hu,a⟩ := c.exists_isMinOn h b.continuousOn
  exact ⟨u,hu,fun v hv => a hv⟩

end HH

/- Compare -/
open Finset Filter Topology
namespace HH

open Matrix

def winner {X : Type} [Fintype X] [Nonempty X] (A : Op X) := (min_exists A).choose
theorem wins {X : Type} [Fintype X] [Nonempty X] (A : Op X) : MinVec A (winner A) :=
  (min_exists A).choose_spec
def bottom {X : Type} [Fintype X] [Nonempty X] (A : Op X) := ev (winner A) A

variable {I : Type} [Fintype I] [DecidableEq I] {w : Edge I → ℝ} {D s h x y t : ℝ}
    {K : ℕ} {u : Vec (Basis I K)}

end HH

/- Average -/
open Finset Filter Topology
namespace HH

variable {I L : Type} [Fintype I] [Fintype L] {f g : I → ℝ} {c : ℝ}
@[simp] theorem size_prod (I L : Type) [Fintype I] [Fintype L] :
    size (I × L) = size I * size L := by simp [size]
theorem sum_const_univ (I : Type) [Fintype I] (c : ℝ) :
    (∑ _i : I, c) = size I * c := by simp [size]
theorem avg_le (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (size_nn I)
theorem avg_abs (f : I → ℝ) : |avg f| ≤ avg (fun i => |f i|) := by
  rw [avg,abs_div,abs_of_nonneg (size_nn I)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (size_nn _)
theorem avg_mul (f : I → ℝ) (c : ℝ) : avg (fun i => f i * c) = avg f * c := by
  rw [avg,avg,← Finset.sum_mul,mul_div_right_comm]
theorem mul_avg (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]
theorem avg_sum (f : I → L → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg]; rw [sum_comm,Finset.sum_div]
theorem avg_prod (f : I × L → ℝ) :
    avg f = avg fun i => avg (fun j => f (i,j)) := by
  simp only [avg, Fintype.sum_prod_type,size_prod,← Finset.sum_div]
  rw [div_div, mul_comm]
theorem avg_const [Nonempty I] (c : ℝ) : (avg fun _ : I => c) = c := by
  rw [avg,sum_const_univ,mul_div_cancel_left₀ _ (size_pos I).ne']

theorem avg_bdd [Nonempty I] (h : ∀ i, |f i| ≤ c) : |avg f| ≤ c :=
  (avg_abs f).trans ((avg_le h).trans_eq (avg_const _))

theorem avg_sum_eq [Nonempty I] (f : I → ℝ) : size I * avg f = ∑ i, f i := by
  rw [avg,mul_div_cancel₀ _ (size_pos I).ne']

def Box {I : Type} (f : I → ℝ) := ∀ i, |f i| ≤ 1

end HH

/- Expect -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] {u : Vec X} {f g : X → ℝ} {a : ℝ}

theorem mean_sum {I : Type} [Fintype I] (u : Vec X) (f : I → X → ℝ) :
    mean u (fun x => ∑ i, f i x) = ∑ i, mean u (f i) := by
  simp only [mean,sum_mul]
  rw [sum_comm]
theorem mean_const (hu : mass u = 1) (a : ℝ) : mean u (fun _ => a) = a := by
  rw [mean,← mul_sum,← mass,hu,mul_one]
theorem mean_diag [DecidableEq X] (u : Vec X) (f : X → ℝ) : ev u (diagonal f) = mean u f :=
  ev_diag ..

end HH

/- Chances -/
open Finset Filter Topology
namespace HH

open Matrix

def prob (a : Bool) (u : ℝ) := (1-sign a*u)/2
variable {K : ℕ} {u v δ : ℝ}
theorem charge_box (x : Ion K) : |charge x| ≤ 1 := by
  unfold charge; split <;> simp

theorem prob_range (a : Bool) (hu : |u| ≤ 1) : prob a u ∈ Set.Icc (0 : ℝ) 1 := by
  have h : |sign a*u| ≤ 1 := by rw [abs_mul,sign_abs,one_mul]; exact hu
  obtain ⟨l,r⟩ := abs_le.mp h
  unfold prob; exact ⟨by linarith,by linarith⟩

variable {X I L : Type} [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]

end HH

/- Product -/
open Finset Filter Topology
namespace HH

open Matrix

def pureVec {X U : Type} [Fintype X] (f : X → Vec U) : Vec (X → U) :=
  fun s => ∏ x, f x (s x)

variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
theorem pure_dot (f g : X → Vec U) :
    pureVec f ⬝ᵥ pureVec g = ∏ x, f x ⬝ᵥ g x := by
  simp only [dotProduct,pureVec,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

omit [DecidableEq U] in
theorem pure_mass (f : X → Vec U) (h : ∀ x, mass (f x) = 1) : mass (pureVec f) = 1 := by
  rw [mass_dot,pure_dot]
  exact prod_eq_one fun x _ => (mass_dot _).symm.trans (h x)

omit [Fintype U] [DecidableEq U] in
theorem pure_at (f : X → Vec U) (x : X) (s : X → U) :
    pureVec f s = f x (s x) * ∏ y ∈ univ.erase x, f y (s y) :=
  (mul_prod_erase _ _ (mem_univ x)).symm

theorem pure_loc (f : Site X → Vec U) (x : Site X) (A : Op U) :
    loc x A *ᵥ pureVec f = pureVec (Function.update f x (A *ᵥ f x)) := by
  funext s
  rw [loc,(place_law x).app,pure_at _ x s,Function.update_self]
  have h (v : Site X → Vec U) (i : U) :
      (∏ y ∈ univ.erase x, v y (Function.update s x i y)) =
      ∏ y ∈ univ.erase x, v y (s y) :=
    prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  have h' : (∏ y ∈ univ.erase x, Function.update f x (A *ᵥ f x) y (s y)) =
      ∏ y ∈ univ.erase x, f y (s y) :=
    prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  rw [h']
  simp only [mulVec,dotProduct,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [pure_at _ x,Function.update_self,h,mul_assoc]

theorem pure_ev (f : Site X → Vec U) (h : ∀ x, mass (f x) = 1) (x : Site X) (A : Op U) :
    ev (pureVec f) (loc x A) = ev (f x) A := by
  rw [ev,pure_loc,pure_dot,prod_eq_single x]
  · rw [Function.update_self];rfl
  · intro y _ hy
    rw [Function.update_of_ne hy,← mass_dot,h]
  · simp

end HH

/- Trial -/
open Finset Filter Topology
namespace HH

open Matrix

def spin (K : ℕ) (v : ℝ) (s : Ion K) := ok s * Real.sqrt (prob s.1.2 v)

variable {K : ℕ} {u : ℝ}

theorem spin_vac (K : ℕ) (u : ℝ) (a : Bool) : spin K u (vac a) = Real.sqrt (prob a u) := by
  rw [spin,ok_vac,one_mul];rfl

theorem spin_sq (K : ℕ) (hu : |u| ≤ 1) (a : Bool) :
    spin K u (vac a) * spin K u (vac a) = prob a u := by
  rw [← sq,spin_vac,Real.sq_sqrt (prob_range a hu).1]

theorem spin_mean (hu : |u| ≤ 1) (f : Ion K → ℝ) :
    mean (spin K u) f = f (vac false)*prob false u + f (vac true)*prob true u := by
  rw [mean,← sum_subset (s₁:={vac false,vac true}) (subset_univ _)]
  · rw [sum_pair (by simp [vac]),sq,spin_sq _ hu,sq,spin_sq _ hu]
  · intro i _ hi
    suffices ok i = 0 by simp [spin,this]
    apply (ok_cases i).resolve_right
    intro h
    apply hi
    rw [h.2]
    cases i.1.2 <;> simp

theorem spin_mass (K : ℕ) (hu : |u| ≤ 1) : mass (spin K u) = 1 := by
  have h := spin_mean (K:=K) hu (fun _ => 1)
  simp [mean,prob,sign] at h
  unfold mass
  linarith

variable {X : Type} [Fintype X] [DecidableEq X] {v : Site X → ℝ}

def trial (K : ℕ) (v : Site X → ℝ) := pureVec (fun x => spin K (v x))

theorem trial_mass (K : ℕ) (h : Box v) : mass (trial K v) = 1 :=
  pure_mass _ fun x => spin_mass K (h x)

theorem trial_on (h : Box v) (x : Site X) (f : Ion K → ℝ) :
    mean (trial K v) (fun s => f (s x)) = f (vac false)*prob false (v x) +
    f (vac true)*prob true (v x) := by
  rw [← mean_diag,← loc_diag,trial,pure_ev _ (fun i => spin_mass _ (h i)),
    mean_diag,spin_mean (h x)]

theorem trial_cost (K : ℕ) (h : Box v) : cost (trial K v) = 0 := by
  rw [cost,mean_diag]
  unfold energy
  rw [mean_sum]
  exact sum_eq_zero fun x _ => by rw [trial_on h x atom];simp [atom,vac]

end HH

/- Density -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
    {m K : ℕ} [NeZero m] {a d : ℝ}

theorem density_total (s : Basis X K) : total s = (2*size X)*density s := by
  unfold density sublattice
  rw [total,Fintype.sum_prod_type,Fintype.sum_bool,
    show (2*size X)*((avg (fun i => charge (s (false,i))) +
      avg (fun i => charge (s (true,i))))/2) =
      size X * avg (fun i => charge (s (false,i))) +
      size X * avg (fun i => charge (s (true,i))) by ring,avg_sum_eq,avg_sum_eq,add_comm]

theorem sublattice_box (a : Bool) (s : Basis X K) : |sublattice a s| ≤ 1 :=
  avg_bdd fun _ => charge_box _

theorem density_box (s : Basis X K) : |density s| ≤ 1 := by
  unfold density
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le (sublattice false s) (sublattice true s),
    sublattice_box false s,sublattice_box true s]

theorem stagger_box (s : Basis X K) : |stagger s| ≤ 1 := by
  unfold stagger
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (sublattice false s) (sublattice true s),
    sublattice_box false s,sublattice_box true s]

end HH

/- VectorMix -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X I L : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype L]
    [Nonempty I] [Nonempty L] {R δ : ℝ} {q : I → L → ℝ}

def grand (f : I → L → ℝ) := avg (fun i => avg (f i))
end HH

/- PairOrder -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K : ℕ}
    {u : Vec (Basis X K)} {A : Op (Ion K)}

omit [Nonempty X] in
theorem avg_dot {Y I L : Type} [Fintype Y] [Fintype I] [Fintype L]
    (v : I → Vec Y) (w : L → Vec Y) :
    (fun s => avg (fun i => v i s)) ⬝ᵥ (fun s => avg (fun j => w j s)) =
      grand fun i j => v i ⬝ᵥ w j := by
  simp only [grand,dotProduct,avg_sum,mul_avg,avg_mul]

end HH

/- Conjugate -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Mirror

variable {K : ℕ}

def flip (x : Ion K) : Ion K := ((x.1.1,!x.1.2),x.2)
def phase (x : Ion K) : ℝ :=
  (if x.1.1 then sign x.1.2 else 1) * (-1:ℝ)^x.2.val

@[simp] theorem flip_flip (x : Ion K) : flip (flip x) = x := by simp [flip]
@[simp] theorem charge_flip (x : Ion K) : charge (flip x) = -charge x := by
  simp [charge,flip];split <;> simp
@[simp] theorem cost_flip (x : Ion K) : atom (flip x) = atom x := rfl
@[simp] theorem phase_square (x : Ion K) : phase x ^ 2 = 1 := by
  unfold phase
  rw [mul_pow,← pow_mul,mul_comm x.2.val 2,pow_mul]
  split <;> simp

theorem reflected_shift (s : Bool) (j n : ℕ) :
    (-1:ℝ)^n * (-1)^j * shift s j n = shift (!s) j n := by
  rw [← pow_add,add_comm n j]
  cases s
  · simp [shift];ring
  · simp only [shift,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    have h : ((-1:ℝ)^(j+n))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
    linear_combination (pol j n * Real.exp (-(1:ℝ)/2) /
      (Real.sqrt j.factorial * Real.sqrt n.factorial)) * h

theorem reflected_ionize (s u : Bool) (x y : Ion K) :
    phase x * phase y * ionize K s u (flip x) (flip y) =
      -sign u * ionize K (!s) (!u) x y := by
  have h : ((flip x).1 = (true,u) ∧ (flip y).1 = (false,s)) ↔
      (x.1 = (true,!u) ∧ y.1 = (false,!s)) := by
    simp [flip,Prod.ext_iff]
  simp only [ionize,tensor,of_apply,unitM,disp,h]
  split
  next k =>
    simp only [phase,k.1,k.2,Bool.false_eq_true,↓reduceIte,sign_not,flip]
    linear_combination -sign u * reflected_shift s y.2.val x.2.val
  · simp

def turn (A : Op (Duo K)) : Op (Duo K) :=
  of fun x y => phase x.2 * phase y.2 * A (x.1,flip x.2) (y.1,flip y.2)

theorem turn_T (A : Op (Duo K)) : turn Aᵀ = (turn A)ᵀ := by
  ext x y; simp only [turn,of_apply,transpose_apply];ring

def piece (K : ℕ) (s u : Bool) :=
  tensor (ionize K s u) (ionize K s u) +
    (-sign s * sign u) • tensor (ionize K s u) (ionize K (!s) (!u))ᵀ

theorem turn_channel (K : ℕ) (s u : Bool) : turn (channel K s u) = piece K s u := by
  ext x y
  have e := reflected_ionize (!s) (!u) x.2 y.2
  simp only [Bool.not_not,sign_not,neg_neg] at e
  have d := reflected_ionize s u y.2 x.2
  simp only [turn,of_apply,channel,piece,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,tensor,transpose_apply]
  linear_combination sign u * ionize K s u x.1 y.1 * e +
    sign s * ionize K s u x.1 y.1 * d +
    (ionize K s u x.1 y.1 * ionize K s u x.2 y.2) * sign_sq u

def creation (K : ℕ) (u : Bool) :=
  ionize K false u - sign u • (ionize K true (!u))ᵀ

theorem turn_hop (K : ℕ) : turn (hop K) =
    ∑ u : Bool, (tensor (creation K u) (creation K u) +
      tensor (creation K u)ᵀ (creation K u)ᵀ) := by
  have h : turn (hop K) = ∑ s : Bool, ∑ u : Bool, (piece K s u + (piece K s u)ᵀ) := by
    simp_rw [← turn_channel,← turn_T]
    ext x y
    simp only [turn,of_apply,hop,Matrix.sum_apply,Matrix.add_apply,mul_sum,mul_add]
  rw [h]
  ext x y
  simp only [Fintype.sum_bool,piece,creation,tensor,of_apply,transpose_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sign,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,↓reduceIte]
  ring

end Mirror
end HH

/- CAR -/
open Finset Filter Topology
namespace HH

open Matrix

theorem anti (u v : Bool) : annihilator u * annihilator v + annihilator v * annihilator u = 0 := by
  cases u <;> cases v <;> simp [annihilator,sign,add_mul,mul_add,unitM_mul]

theorem car (u v : Bool) :
    annihilator u * (annihilator v)ᵀ + (annihilator v)ᵀ * annihilator u =
      if u = v then 1 else 0 := by
  cases u <;> cases v <;> simp [annihilator,sign,add_mul,mul_add,
    unitM_mul,unitM_T,transpose_add,transpose_neg]
  all_goals ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [unitM,Matrix.one_apply]

theorem local_number (u : Bool) :
    (annihilator u)ᵀ * annihilator u = diagonal (occupation u) := by
  cases u <;> simp [annihilator,sign,add_mul,mul_add,unitM_mul,
    unitM_T,transpose_add,transpose_neg]
  all_goals ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [unitM,diagonal_apply,occupation]

theorem pair_fermion :
    annihilator true * annihilator false = unitM (false,false) (false,true) := by
  simp [annihilator,sign,add_mul,mul_add,unitM_mul]

theorem particle_charge {K : ℕ} (x : Ion K) :
    charge x = occupation false x.1 + occupation true x.1 - 1 := by
  rcases x with ⟨⟨a,b⟩,n⟩
  cases a <;> cases b <;> norm_num [sign,charge,occupation]

theorem hubbard {K : ℕ} (x : Ion K) :
    charge x ^ 2 + (if x.1.1 then 1/2 else 0) =
      (occupation false x.1-1/2)*(occupation true x.1-1/2)+3/4 := by
  rcases x with ⟨⟨a,b⟩,n⟩
  cases a <;> cases b <;> norm_num [sign,charge,occupation]

theorem electron_pair (K : ℕ) :
    electronOp K (annihilator true * annihilator false) = pairOp K := by
  rw [pair_fermion]
  ext x y
  simp only [electronOp,unitM,of_apply,pairOp,tensor,bare,pairW]
  split
  next h => simp [numberWave,h.1,h.2,mul_comm]
  · simp

theorem electron_single (K : ℕ) (u : Bool) :
    electronOp K (annihilator u) = (ionize K false u)ᵀ + sign u • ionize K true (!u) := by
  ext x y
  simp only [electronOp,annihilator,ionize,unitM,of_apply,tensor,disp,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,transpose_apply]
  by_cases h : x.1 = (false,false) ∧ y.1 = (true,u)
  · simp [h.1,h.2,numberWave]
  by_cases g : x.1 = (true,!u) ∧ y.1 = (false,true)
  · simp [g.1,g.2,numberWave]
  have q : ¬ (y.1 = (true,u) ∧ x.1 = (false,false)) := fun k => h k.symm
  simp [h,g,q]

end HH

/- Atomic -/
open Finset Filter Topology
namespace HH

open Matrix

open Real

theorem lower (s : Bool) (j n : ℕ) :
    √(↑(n+1) : ℝ) * shift s j (n+1) =
    sign s * shift s j n + √(j : ℝ) * shift s (j-1) n := shift_lower s j n

theorem raise (s : Bool) (j n : ℕ) :
    √(↑(j+1) : ℝ) * shift s (j+1) n =
    -sign s * shift s j n + √(n : ℝ) * shift s j (n-1) := by
  simp only [shift_swap s,lower,sign_not]

theorem shifted_level (s : Bool) (j n : ℕ) :
    ((n:ℝ)+1)*shift s j n + -sign s *
      (√(↑(n+1) : ℝ)*shift s j (n+1) + √(n:ℝ)*shift s j (n-1)) =
      (j:ℝ)*shift s j n := by
  have a : (n:ℝ)*shift s j n = √(n:ℝ) *
      (sign s*shift s j (n-1)+√(j:ℝ)*shift s (j-1) (n-1)) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,← lower,← mul_assoc,← sq,sq_sqrt (by positivity)]
  have b : (j:ℝ)*shift s j n = √(j:ℝ) *
      (-sign s*shift s (j-1) n+√(n:ℝ)*shift s (j-1) (n-1)) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one,← raise,← mul_assoc,← sq,sq_sqrt (by positivity)]
  rw [lower]
  linear_combination a - b - shift s j n * sign_sq s

theorem atomic_level {K : ℕ} (x : Ion K) (n : ℕ) :
    atomicAction x n = atom x * numberWave x n := by
  unfold atomicAction
  rw [add_assoc,← hubbard]
  rcases x with ⟨⟨a,b⟩,j⟩
  cases a
  · simpa [charge,atom,numberWave] using shifted_level b j.val n
  · by_cases h : n = j.val <;> simp [numberWave,atom,charge,h]

end HH
