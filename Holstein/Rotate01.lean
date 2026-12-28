module

public import Holstein.Fock09

/- Local Schrieffer–Wolff rotation and effective two-hop lemmas. -/
@[expose] public section
noncomputable section

/- Virtual -/
open Finset Filter Topology
namespace HH

open Real

def virtual (K : ℕ) (s t : Bool) :=
  ∑ i : Fin (K+1), ∑ j : Fin (K+1), prop s t (i,j)

theorem virtual_tendsto (s t : Bool) : Tendsto (fun K => virtual K s t)
    atTop (𝓝 (if s = t then Δ * J else J)) := by
  have h : Tendsto (fun k : ℕ => range (k+1)) atTop atTop :=
    tendsto_finset_range.comp (tendsto_add_atTop_nat 1)
  have ha : Tendsto (fun k : ℕ => (range (k+1), range (k+1))) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact h.prodMk h
  have hb : Tendsto (fun k : ℕ => range (k+1) ×ˢ range (k+1)) atTop atTop :=
    tendsto_finsetProd_atTop.comp ha
  have hc : Tendsto (fun q : Finset (ℕ × ℕ) => ∑ p ∈ q, prop s t p) atTop _ := prop_sum s t
  refine (hc.comp hb).congr (fun k => ?_)
  dsimp [virtual]
  rw [sum_product]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (k+1), prop s t (i,j))]
  exact sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range (fun j => prop s t (i,j)) _).symm

end HH

/- Forms -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] {u v : Vec I} {A B : Op I} {c d : ℝ}

theorem ev_add (u : Vec I) (A B : Op I) : ev u (A+B) = ev u A + ev u B := by
  rw [ev, add_mulVec, dotProduct_add]; rfl
@[simp] theorem ev_zero (u : Vec I) : ev u 0 = 0 := by simp [ev]
theorem ev_T (u : Vec I) (A : Op I) : ev u Aᵀ = ev u A := by
  rw [ev, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]; rfl

theorem Bnd.neg (ha : Bnd A c) : Bnd (-A) c := by
  exact ⟨ha.1,fun u => by rw [neg_mulVec, len_neg]; exact ha.2 u⟩

theorem Bnd.sub (ha : Bnd A c) (hb : Bnd B d) : Bnd (A-B) (c+d) :=
  sub_eq_add_neg A B ▸ ha.add hb.neg

variable [DecidableEq I]

end HH

/- Embed -/
open Finset Filter Topology
namespace HH

open Matrix

namespace Coord

variable {I U : Type} {g : I → U} {p : I → U → I}
    (l : Coord g p)
include l

variable [DecidableEq I]

variable [Fintype U] [Fintype I]

omit l [Fintype U] [Fintype I] in
theorem smul (g : I → U) (p : I → U → I) (c : ℝ) (A : Op U) :
    embed g p (c • A) = c • embed g p A := by
  ext i j; by_cases h : p i (g j) = j <;> simp [embed, h]

end Coord

end HH

/- Site -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I U : Type} {e f : Edge I}

def Apart (e f : Edge I) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2
theorem Apart.flip (h : Apart e f) : Apart f e := ⟨Ne.symm h.1,Ne.symm h.2⟩
theorem Apart.L (h : Apart e f) : Off (left e) f :=
  ⟨fun w => h.1 (congrArg Prod.snd w),lr _ _⟩
theorem Apart.R (h : Apart e f) : Off (right e) f :=
  ⟨rl _ _,fun w => h.2 (congrArg (fun z : Site I => z.2) w)⟩

variable [DecidableEq I]
open Function

theorem view_put {s : Conf I U} (h : Apart e f) (a : U × U) :
    view e (put f s a) = view e s := by rw [view,put_off h.L,put_off h.R]; rfl

theorem put_swap (h : Apart e f) (s : Conf I U) (a b : U × U) :
    put f (put e s a) b = put e (put f s b) a := by
  funext x
  by_cases h₁ : x = left f
  · subst x; rw [put_L,put_off h.flip.L,put_L]
  by_cases h₂ : x = right f
  · subst x; rw [put_R,put_off h.flip.R,put_R]
  rw [put_off ⟨h₁,h₂⟩]
  by_cases h₃ : x = left e
  · simp [h₃]
  by_cases h₄ : x = right e
  · simp [h₄]
  rw [put_off ⟨h₃,h₄⟩, put_off ⟨h₃,h₄⟩,put_off ⟨h₁,h₂⟩]

variable [Fintype I] [DecidableEq U] [Fintype U]

theorem bond_comm (h : Apart e f) (A B : Op (U × U)) :
    bond e A * bond f B = bond f B * bond e A :=
  (bond_law U e).prod_app (bond_law U f) (fun _ => view_put h)
    (fun _ => view_put h.flip) (put_swap h) A B

theorem bond_mul (e : Edge I) (A B : Op (U × U)) :
    bond e (A*B) = bond e A * bond e B := (bond_law U e).mul A B
end HH

/- Tensor -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I U V : Type} [DecidableEq U] [DecidableEq V]

variable [Fintype U] [Fintype V]

variable [Fintype I] [DecidableEq I]
open Function

omit [Fintype U] in
theorem bond_smul (e : Edge I) (c : ℝ) (A : Op (U × U)) :
    bond e (c • A) = c • bond e A := Coord.smul ..
omit [Fintype U] in
theorem bond_diag (e : Edge I) (d : U × U → ℝ) :
    bond e (diagonal d) = diagonal (fun s => d (view e s)) := (bond_law U e).diag _

end HH

/- Ion -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K : ℕ}

def defect {K : ℕ} (a : Ion K) := 1 - ok a
def good {K : ℕ} (a : Duo K) := ok a.1 * ok a.2
def P (K : ℕ) : Op (Duo K) := diagonal good
def resol {K : ℕ} (a : Duo K) : ℝ := 1 / (1 + a.1.2.val + a.2.2.val : ℝ)
def liftOp (K : ℕ) : Op (Duo K) := diagonal resol * hop K * P K
def gain (K : ℕ) : Op (Duo K) := P K * hop K * liftOp K

theorem OK (a : Ion K) : ok a = 0 ∨ ok a = 1 := (ok_cases a).imp_right And.left
theorem good_cases (a : Duo K) : good a = 0 ∨ good a = 1 := by
  unfold good
  rcases OK a.1 with h|h <;> rcases OK a.2 with g|g <;> simp [h,g]
theorem good_vac {a : Duo K} (h : good a ≠ 0) :
    a = (vac a.1.1.2,vac a.2.1.2) := by
  unfold good at h
  exact Prod.ext ((ok_cases a.1).resolve_left (left_ne_zero_of_mul h)).2
    ((ok_cases a.2).resolve_left (right_ne_zero_of_mul h)).2

theorem atom_gap (a : Ion K) : defect a ≤ 2 * atom a := by
  by_cases h : a.1.1 = true
  · simp [defect,ok,atom,h]; linarith [Nat.cast_nonneg (α:=ℝ) a.2.val]
  simp only [atom,defect,ok,Bool.not_eq_true _ |>.mp h, Bool.false_eq_true, ↓reduceIte,true_and]
  split
  next he => simp [he]
  next hn =>
    have hv : (1:ℝ) ≤ a.2.val := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (show a.2.val ≠ 0 from fun w => hn (Fin.ext w)))
    linarith

theorem P_bound (K : ℕ) : Bnd (P K) 1 := by
  refine Bnd.diag zero_le_one fun a => ?_
  rcases good_cases a with h|h <;> simp [h]
theorem lift_bound (K : ℕ) : Bnd (liftOp K) 16 := by
  have h : Bnd (diagonal (resol (K:=K))) 1 := by
    refine Bnd.diag zero_le_one fun a => ?_
    unfold resol
    rw [abs_of_nonneg (by positivity)]
    apply div_le_self zero_le_one
    linarith [Nat.cast_nonneg (α:=ℝ) a.1.2.val, Nat.cast_nonneg (α:=ℝ) a.2.2.val]
  simpa [liftOp] using (h.mul (hop_bound K)).mul (P_bound K)
theorem gain_bound (K : ℕ) : Bnd (gain K) 256 := by
  convert ((P_bound K).mul (hop_bound K)).mul (lift_bound K) using 1
  all_goals norm_num [gain]
theorem gain_T (K : ℕ) : (gain K)ᵀ = gain K := by
  simp only [gain,liftOp,P,transpose_mul,diagonal_transpose,hop_T,Matrix.mul_assoc]

end HH

/- Channels -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K : ℕ} {x y : Duo K}

def pairCost (x : Duo K) := atom x.1 + atom x.2
def OddHop (A : Op (Duo K)) : Prop :=
  ∀ ⦃x y⦄, A x y ≠ 0 → par x.1 = -par y.1 ∧ par x.2 = -par y.2

theorem hop_odd (K : ℕ) : OddHop (hop K) :=
  fun _ _ h => ⟨(hop_info h).1,(hop_info h).2.1⟩

theorem lift_entry (x y : Duo K) :
    liftOp K x y = resol x * hop K x y * good y := by
  rw [liftOp,P,mul_diagonal,diagonal_mul]
theorem lift_support (h : liftOp K x y ≠ 0) : hop K x y ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((lift_entry x y) ▸ h :
    resol x * hop K x y * good y ≠ 0))
theorem lift_odd (K : ℕ) : OddHop (liftOp K) :=
  fun _ _ h => hop_odd K (lift_support h)

theorem cost_hop (h : hop K x y ≠ 0) (a : good y ≠ 0) :
    good x = 0 ∧ (pairCost x - pairCost y) * resol x = 1 := by
  obtain ⟨l,r,_⟩ := hop_info h
  obtain ⟨s,t,ey⟩ : ∃ s t, y = (vac s,vac t) := ⟨_,_,good_vac a⟩
  subst y
  have hl : x.1.1.1 = true := by
    cases e : x.1.1.1
    · norm_num [par,sign,vac,e] at l
    · rfl
  have hr : x.2.1.1 = true := by
    cases e : x.2.1.1
    · norm_num [par,sign,vac,e] at r
    · rfl
  constructor
  · simp [good,ok,hl]
  · simp [pairCost,atom,hl,hr,vac,resol]
    field_simp
    ring

theorem local_rotate (K : ℕ) :
    diagonal pairCost * liftOp K - liftOp K * diagonal pairCost = hop K * P K := by
  ext x y
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,lift_entry,P,mul_diagonal]
  by_cases h : hop K x y = 0
  · simp [h]
  by_cases a : good y = 0
  · simp [a]
  linear_combination hop K x y * good y * (cost_hop h a).2

theorem P_kill (K : ℕ) : P K * hop K * P K = 0 ∧ P K * liftOp K = 0 := by
  constructor <;> ext x y <;>
    simp only [P, mul_diagonal,diagonal_mul,lift_entry,Matrix.zero_apply] <;>
    by_cases h : hop K x y = 0 <;> by_cases a : good y = 0
  all_goals simp [h,a]
  all_goals simp [(cost_hop h a).1]

theorem P_sq (K : ℕ) : P K * P K = P K := by
  rw [P,diagonal_mul_diagonal]
  congr 1
  funext x; rcases good_cases x with h|h <;> simp [h]

theorem lift_P (K : ℕ) : liftOp K * P K = liftOp K := by
  rw [liftOp,Matrix.mul_assoc _ (P K),P_sq]

theorem active (s t : Bool) (x : Duo K) :
    hop K x (vac s,vac t) =
    if t = !s ∧ x.1.1.1 = true ∧ x.2.1 = (true,!x.1.1.2) then
      sign x.1.1.2 * amp s x.1.2 x.2.2 else 0 := by
  obtain ⟨⟨⟨p,u⟩,m⟩,⟨⟨q,v⟩,n⟩⟩ := x
  simp only [hop,Matrix.sum_apply,Matrix.add_apply,transpose_apply,channel,Matrix.smul_apply,
    smul_eq_mul,tensor,of_apply,ionize,unitM,vac,disp,Fin.val_zero,Prod.mk.injEq,
    Bool.false_eq_true,false_and,↓reduceIte,zero_mul,mul_zero,add_zero]
  by_cases a : p = true ∧ q = true
  · obtain ⟨rfl,rfl⟩ := a
    cases s <;> cases t <;> cases u <;> cases v <;> simp [amp]
  · simp only [not_and] at a
    cases p <;> cases q <;> simp_all

end HH

/- Gain -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K : ℕ}

def polPair (K : ℕ) (s : Bool) : Duo K := (vac s,vac (!s))
def entryOp (K : ℕ) (s t : Bool) := unitM (polPair K s) (polPair K t)
def spinGain (K : ℕ) : Op (Duo K) :=
  ∑ s : Bool, ∑ t : Bool, (2 * (if s = t then Δ else 1)) • entryOp K s t

theorem gain_entry (x y : Duo K) :
    gain K x y = good x * good y *
      ∑ z, (hop K z x * hop K z y) / (1 + z.1.2.val + z.2.2.val : ℝ) := by
  rw [gain,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have h : hop K x z = hop K z x := by
    change (hop K)ᵀ z x = hop K z x
    rw [hop_T]
  rw [P,diagonal_mul,lift_entry,h,resol]
  ring

private theorem sum_labels (f : Duo K → ℝ) :
    (∑ z, f z) =
    ∑ i : Ph K, ∑ j : Ph K, ∑ a : Label, ∑ b : Label, f ((a,i),(b,j)) := by
  rw [Fintype.sum_prod_type]
  have h (g : Ion K → ℝ) := Fintype.sum_prod_type g
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [show ∀ a : Label, (∑ b : Label, ∑ j : Ph K, f ((a,i),(b,j))) =
    ∑ j : Ph K, ∑ b : Label, f ((a,i),(b,j)) from fun _ => sum_comm]
  rw [sum_comm]

theorem gain_vac (K : ℕ) (s u t v : Bool) :
    gain K (vac s,vac u) (vac t,vac v) =
    if u = !s ∧ v = !t then 2 * virtual K s t else 0 := by
  rw [gain_entry,sum_labels]
  simp only [good,ok_vac,one_mul,active]
  by_cases a : u = !s ∧ v = !t
  · obtain ⟨rfl,rfl⟩ := a
    simp only [true_and, ↓reduceIte, virtual, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [Fintype.sum_prod_type,sign,prop]
    ring
  · push Not at a
    by_cases h : u = !s
    · simp [h,a h]
    simp [h]

theorem gain_expand (K : ℕ) :
    gain K = ∑ s : Bool, ∑ t : Bool, (2 * virtual K s t) • entryOp K s t := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,entryOp,unitM,of_apply]
  by_cases hx : good x = 0
  · have h (s) : x ≠ polPair K s := by rintro rfl; simp [good,polPair,ok_vac] at hx
    simp [gain_entry,hx,h]
  by_cases hy : good y = 0
  · have h (s) : y ≠ polPair K s := by rintro rfl; simp [good,polPair,ok_vac] at hy
    simp [gain_entry,hy,h]
  obtain ⟨s,u,rfl⟩ : ∃ s u, x = (vac s,vac u) := ⟨_,_,good_vac hx⟩
  obtain ⟨t,v,rfl⟩ : ∃ t v, y = (vac t,vac v) := ⟨_,_,good_vac hy⟩
  rw [gain_vac]
  cases s <;> cases u <;> cases t <;> cases v <;> simp [polPair,vac]

theorem spin_approx {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in atTop, Bnd (gain K - J • spinGain K) ε := by
  have h (s t : Bool) : ∀ᶠ K in atTop,
      |virtual K s t - J * (if s = t then Δ else 1)| < ε/8 := by
    have a := virtual_tendsto s t
    have b : (if s = t then Δ * J else J) = J * (if s = t then Δ else 1) := by
      split <;> ring
    rw [b] at a
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp a _ (by positivity : 0 < ε/8))
  filter_upwards [eventually_all.mpr (fun s => eventually_all.mpr (h s))] with K hK
  have u (s t : Bool) :
      Bnd ((2 * virtual K s t) • entryOp K s t -
        J • (2 * (if s = t then Δ else 1)) • entryOp K s t) (ε/4) := by
    rw [smul_smul, ← sub_smul,show 2 * virtual K s t - J * (2 * (if s = t then Δ else 1)) =
        2 * (virtual K s t - J * (if s = t then Δ else 1)) by ring]
    refine ((unitM_bound ..).smul _).mono ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_one]
    linarith [hK s t]
  rw [gain_expand, spinGain]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (Bnd.sum (s:=univ) (fun s _ => Bnd.sum (s:=univ) fun t _ => u s t)).mono ?_
  simp
  linarith

end HH

/- String -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}
    {e f : Edge I} {s t : Conf I (Ion K)} {A B : Op (Duo K)}

omit [DecidableEq I] in
theorem string_square (e : Edge I) (s : Conf I (Ion K)) : string e s * string e s = 1 := by
  rw [← sq,← sq_abs,string_abs,one_pow]

theorem JW_mul (e : Edge I) (A B : Op (Duo K)) : JW e A * JW e B = bond e (A*B) := by
  have h : diagonal (string (K:=K) e) * diagonal (string e) = 1 := by
    rw [diagonal_mul_diagonal]; simp [string_square]
  rw [JW,JW,← Matrix.mul_assoc, Matrix.mul_assoc _ (bond e A),← string_comm,
      ← Matrix.mul_assoc,h,one_mul,bond_mul]

def crosses (e f : Edge I) : ℝ :=
  (if rank e.1 < rank f.1 then -1 else 1) * (if rank e.2 < rank f.2 then -1 else 1)

omit [DecidableEq I] in
theorem crosses_symm (h : Apart e f) : crosses e f = crosses f e := by
  have a : Function.Injective (rank (I:=I)) :=
    fun _ _ eq => (Fintype.equivFin I).injective (Fin.ext eq)
  unfold crosses
  have ha := a.ne h.1
  have hb := a.ne h.2
  split_ifs <;> first | rfl | norm_num
  all_goals omega

private theorem flip_one {x y : I} {a b : I → ℝ}
    (hs : ∀ i, a i = if i = y then -b i else b i) :
    (∏ i, if rank x < rank i then a i else 1) =
    (if rank x < rank y then (-1:ℝ) else 1) * ∏ i, if rank x < rank i then b i else 1 := by
  rw [← Fintype.prod_ite_eq y (fun _ => if rank x < rank y then (-1:ℝ) else 1) (M:=ℝ)]
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i = y
  · subst i; rw [hs]; split_ifs <;> simp_all
  · simp [hs,h,Ne.symm h]

theorem string_other (e : Edge I) (odd : OddHop A) (h : bond f A s t ≠ 0) :
    string e s = crosses e f * string e t := by
  obtain ⟨p,m⟩ := bond_ne h
  obtain ⟨l,r⟩ := odd m
  have w {x} (a : Off x f) : s x = t x := (put_off a s (view f t)).symm.trans
    (congrFun p x)
  have a (i : I) : sign (s (false,i)).1.1 = if i = f.1 then
      -sign (t (false,i)).1.1 else sign (t (false,i)).1.1 := by
    by_cases h : i = f.1
    · subst i; rw [ite_eq_left rfl]; exact l
    rw [ite_eq_right h,w ⟨by simp [left,h],by simp [right]⟩]
  have b (i : I) : sign (s (true,i)).1.1 = if i = f.2 then
      -sign (t (true,i)).1.1 else sign (t (true,i)).1.1 := by
    by_cases h : i = f.2
    · subst i; rw [ite_eq_left rfl]; exact r
    rw [ite_eq_right h,w ⟨by simp [left],by simp [right,h]⟩]
  unfold string crosses
  rw [flip_one (x:=e.1) a,flip_one (x:=e.2) b,mul_mul_mul_comm]

theorem string_twist (e : Edge I) (f : Edge I) (odd : OddHop A) :
    diagonal (string e) * bond f A = crosses e f • (bond f A * diagonal (string e)) := by
  ext s t
  rw [diagonal_mul,Matrix.smul_apply,mul_diagonal,smul_eq_mul]
  by_cases h : bond f A s t = 0
  · simp [h]
  rw [string_other e odd h]; ring

theorem JW_comm (apart : Apart e f) (a : OddHop A) (b : OddHop B) :
    JW e A * JW f B = JW f B * JW e A := by
  have aux (i j : Edge I) (C D : Op (Duo K)) (o : OddHop C) :
      JW i C * JW j D =
        crosses j i • (diagonal (string i) * diagonal (string j) * (bond i C * bond j D)) := by
    have hc : crosses j i * crosses j i = 1 := by unfold crosses; split_ifs <;> norm_num
    have w := congrArg (fun z : Op (Conf I (Ion K)) => crosses j i • z)
      (string_twist j i o)
    simp only [smul_smul,hc,one_smul] at w
    unfold JW
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (bond i C), ← w]
    simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul]
  have d : diagonal (string (K:=K) f) * diagonal (string e) =
      diagonal (string e) * diagonal (string f) := by
    simp only [diagonal_mul_diagonal,mul_comm]
  rw [aux e f A B a,aux f e B A b,crosses_symm apart,d,bond_comm apart]

end HH

/- Rotation -/
open Finset Filter Topology
namespace HH

open Matrix

def br {X : Type} [Fintype X] (A B : Op X) := A * B - B * A

theorem br_sumL {X L : Type} [Fintype X] (s : Finset L) (F : L → Op X) (A : Op X) :
    br (∑ i ∈ s, F i) A = ∑ i ∈ s, br (F i) A := by
  simp only [br,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
theorem br_sumR {X L : Type} [Fintype X] (A : Op X) (s : Finset L) (F : L → Op X) :
    br A (∑ i ∈ s, F i) = ∑ i ∈ s, br A (F i) := by
  simp only [br,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
theorem br_smulL {X : Type} [Fintype X] (c : ℝ) (A B : Op X) :
    br (c • A) B = c • br A B := by simp only [br,smul_mul_assoc,mul_smul_comm,smul_sub]
theorem br_smulR {X : Type} [Fintype X] (A : Op X) (c : ℝ) (B : Op X) :
    br A (c • B) = c • br A B := by simp only [br,smul_mul_assoc,mul_smul_comm,smul_sub]
theorem br_subL {X : Type} [Fintype X] (A B C : Op X) :
    br (A-B) C = br A C - br B C := by
  simp only [br,sub_mul,mul_sub]
  abel

theorem br_diag {X : Type} [Fintype X] [DecidableEq X] (f : X → ℝ) (A : Op X) (i j : X) :
    br (diagonal f) A i j = (f i - f j) * A i j := by
  rw [br,Matrix.sub_apply,diagonal_mul,mul_diagonal]; ring

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}
    {e f : Edge I} {s t : Basis I K} {A : Op (Duo K)}

def rotate (K : ℕ) (w : Edge I → ℝ) := ∑ e, w e • JW e (liftOp K)
def bonus (K : ℕ) (w : Edge I → ℝ) := ∑ e, (w e)^2 • bond e (gain K)

theorem total_rotate (e : Edge I) : br (diagonal total) (JW e (liftOp K)) = 0 := by
  ext s t
  rw [br_diag,Matrix.zero_apply]
  by_cases h : JW e (liftOp K) s t = 0
  · rw [h,mul_zero]
  have a := JW_ne h
  apply mul_eq_zero_of_left
  exact (change_two e a.1 charge).trans (sub_eq_zero.mpr (hop_info (lift_support a.2)).2.2)

theorem JW_mul_bond (e : Edge I) (A B : Op (Duo K)) :
    JW e A * bond e B = JW e (A*B) := by
  rw [JW,JW,Matrix.mul_assoc,bond_mul]
theorem bond_mul_JW (e : Edge I) (A B : Op (Duo K)) :
    bond e A * JW e B = JW e (A*B) := by
  rw [JW,JW,← Matrix.mul_assoc,← string_comm,Matrix.mul_assoc,bond_mul]
@[simp] theorem JW_zero (e : Edge I) : JW e (0 : Op (Duo K)) = 0 := by
  ext i j; simp [JW,bond,embed]

theorem atomic_rotate (e : Edge I) :
    br (diagonal energy) (JW e (liftOp K)) = JW e (hop K) * bond e (P K) := by
  rw [JW_mul_bond,← local_rotate]
  ext s t
  rw [br_diag,JW,JW,diagonal_mul,diagonal_mul]
  unfold bond embed
  simp only [of_apply]
  split
  next h =>
    rw [energy,energy,change_two e h atom,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    unfold pairCost view
    ring
  · ring

theorem global_charge (K : ℕ) (w : Edge I → ℝ) :
    br (diagonal total) (rotate K w) = 0 := by
  simp only [rotate,br_sumR,br_smulR,total_rotate,smul_zero,sum_const_zero]

theorem bonus_T (K : ℕ) (w : Edge I → ℝ) : (bonus K w)ᵀ = bonus K w := by
  simp only [bonus,transpose_sum,transpose_smul,bond_T,gain_T]

theorem gain_far (h : Apart e f) (K : ℕ) :
    bond e (gain K) * JW f (liftOp K) = JW f (liftOp K) * bond e (gain K) := by
  have w : bond e (P K) * JW f (liftOp K) = JW f (liftOp K) * bond e (P K) := by
    rw [P,bond_diag]
    ext s t
    rw [diagonal_mul,mul_diagonal]
    by_cases a : JW f (liftOp K) s t = 0
    · simp [a]
    have k : view e t = view e s := (congrArg (view e) (JW_ne a).1).symm.trans (view_put h _)
    rw [k,mul_comm]
  rw [gain,Matrix.mul_assoc,bond_mul,← JW_mul]
  exact (show Commute _ _ from w).mul_left
    ((show Commute _ _ from JW_comm h (hop_odd _) (lift_odd _)).mul_left
      (JW_comm h (lift_odd _) (lift_odd _)))

end HH

/- Project -/
open Finset Filter Topology
namespace HH

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {A R : Op X} {u : Vec X} {c : ℝ}

theorem compression (a : Bnd A c) (r : Rᵀ = R) (b : Bnd R 1) (hu : mass u = 1) :
    |ev u A - ev u (R*A*R)| ≤ 2*c * len ((1-R) *ᵥ u) := by
  have h : A - R*A*R = (1-R)*A + R*A*(1-R) := by
    rw [sub_mul,one_mul,mul_sub,mul_one]; abel
  rw [← ev_sub,h,ev_add,ev_mul,transpose_sub,transpose_one,r,ev_mul]
  refine (abs_add_le ..).trans ?_
  have h₁ := (cs (((1:Op X)-R) *ᵥ u) (A *ᵥ u)).trans
    (mul_le_mul_of_nonneg_left (a.2 u) (len_nonneg _))
  have h₂ := (cs ((R*A)ᵀ *ᵥ u) ((1-R) *ᵥ u)).trans
    (mul_le_mul_of_nonneg_right ((b.mul a).T.2 u) (len_nonneg _))
  rw [len_one hu,mul_one] at h₁
  rw [len_one hu,mul_one,one_mul] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem split_project (a : Bnd A c) (sym : Aᵀ = A) (r : Rᵀ = R) (z : R*A*R = 0)
    (u : Vec X) :
    |ev u A - 2 * ev u (A*R)| ≤ c * mass ((1-R) *ᵥ u) := by
  have h : ev u (R*A) = ev u (A*R) := by rw [← ev_T u (R*A),transpose_mul,r,sym]
  have hp : ev u A - 2 * ev u (A*R) = ev u ((1-R)*A*(1-R)) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,sub_mul,z,sub_zero,ev_sub,ev_sub,h]; ring
  rw [hp,Matrix.mul_assoc,ev_mul,transpose_sub,transpose_one,r,← mulVec_mulVec]
  exact a.expect _

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}
    {e f : Edge I} {s t : Basis I K}

def Leak (u : Vec (Basis I K)) (e : Edge I) :=
  mass ((1 - bond e (P K)) *ᵥ u)
def err (u : Vec (Basis I K)) (e : Edge I) := Real.sqrt (Leak u e)

theorem leak_nonneg (u : Vec (Basis I K)) (e : Edge I) : 0 ≤ Leak u e := mass_nonneg _
theorem err_nonneg (u : Vec (Basis I K)) (e : Edge I) : 0 ≤ err u e := Real.sqrt_nonneg _
theorem err_sq (u : Vec (Basis I K)) (e : Edge I) : err u e ^2 = Leak u e :=
  Real.sq_sqrt (leak_nonneg _ _)

theorem proj_T (e : Edge I) : (bond e (P K))ᵀ = bond e (P K) := by
  rw [bond_T,P,diagonal_transpose]

theorem proj_zero (e : Edge I) : bond e (P K) * JW e (hop K) * bond e (P K) = 0 := by
  rw [bond_mul_JW,JW_mul_bond,(P_kill K).1,JW_zero]

theorem split_edge (u : Vec (Basis I K)) (e : Edge I) :
    |ev u (JW e (hop K)) - 2 * ev u (br (diagonal energy) (JW e (liftOp K)))|
       ≤ 16 * Leak u e := by
  rw [atomic_rotate]
  exact split_project ((hop_bound K).JW' e) (by rw [JW_T,hop_T]) (proj_T _) (proj_zero _) _

theorem hop_small {u : Vec (Basis I K)} (hu : mass u = 1) (e : Edge I) :
    |ev u (JW e (hop K))| ≤ 32 * err u e := by
  have h := compression ((hop_bound K).JW' e) (proj_T e) ((P_bound K).bond' e) hu
  rw [proj_zero,ev_zero,sub_zero,show (2:ℝ)*16 = 32 by norm_num] at h
  exact h

private theorem far_odd {u v : Basis I K} (a : JW e (hop K) s u ≠ 0)
    (b : JW f (liftOp K) u v ≠ 0) (c : good (view f v) ≠ 0) (d : e ≠ f) :
    good (view f s) = 0 := by
  by_contra g
  obtain ⟨l,r⟩ := lift_odd K (JW_ne b).2
  have w (x : Site I) (h : Off x e) :
      u x = s x := (congrFun (JW_ne a).1 x).symm.trans (put_off h s _)
  have p : ∀ {x : Duo K}, good x ≠ 0 → par x.1 = 1 ∧ par x.2 = 1 := by
    intro x hx
    obtain ⟨y,z,h⟩ : ∃ y z, x = (vac y,vac z) := ⟨_,_,good_vac hx⟩
    rw [h]; simp [vac,par,sign]
  rw [(p c).1] at l
  rw [(p c).2] at r
  by_cases h : f.1 = e.1
  · have h' : f.2 ≠ e.2 := fun k => d (Prod.ext h.symm k.symm)
    have z : (view f u).2 = (view f s).2 :=
      w _ ⟨rl _ _,fun t => h' (congrArg (fun i : Site I => i.2) t)⟩
    rw [z,(p g).2] at r; norm_num at r
  · have z : (view f u).1 = (view f s).1 :=
      w _ ⟨fun t => h (congrArg (fun i : Site I => i.2) t),lr _ _⟩
    rw [z,(p g).1] at l; norm_num at l

theorem crossed (d : e ≠ f) (K : ℕ) :
    bond f (P K) * (JW e (hop K) * JW f (liftOp K)) * bond f (P K) = 0 := by
  rw [P,bond_diag]
  ext s t
  rw [mul_diagonal,diagonal_mul,Matrix.mul_apply,Matrix.zero_apply]
  by_cases a : good (view f t) = 0
  · rw [a,mul_zero]
  by_cases b : good (view f s) = 0
  · rw [b,zero_mul,zero_mul]
  rw [sum_eq_zero, mul_zero, zero_mul]
  intro u _
  by_contra h
  exact b (far_odd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h) a d)

theorem rotated_gain (e f : Edge I) (K : ℕ) :
    bond f (P K) * br (JW e (hop K)) (JW f (liftOp K)) * bond f (P K) =
      if e = f then bond e (gain K) else 0 := by
  rw [br,mul_sub,sub_mul,← Matrix.mul_assoc (bond f (P K)) (JW f _),bond_mul_JW,
      (P_kill K).2,JW_zero,zero_mul,zero_mul,sub_zero]
  split
  next h =>
    subst f
    rw [JW_mul,← bond_mul,← bond_mul,Matrix.mul_assoc,Matrix.mul_assoc (hop K),lift_P,
      gain,Matrix.mul_assoc]
  next h => exact crossed h K

theorem bracket_error {u : Vec (Basis I K)} (hu : mass u = 1) (e f : Edge I) :
    |ev u (br (JW e (hop K)) (JW f (liftOp K))) -
      (if e = f then ev u (bond e (gain K)) else 0)| ≤ 1024 * err u f := by
  have a := (hop_bound K).JW' e
  have b := (lift_bound K).JW' f
  have w := compression ((a.mul b).sub (b.mul a)) (proj_T f) ((P_bound K).bond' f) hu
  change |ev u (br _ _) - ev u (bond f (P K) * br _ _ * bond f (P K))| ≤ _ at w
  rw [rotated_gain,show (2:ℝ)*(16*16+16*16) = 1024 by norm_num] at w
  split <;> rename_i h <;> simpa only [h, ↓reduceIte,ev_zero,sub_zero,err,len,Leak] using w

end HH

/- Volume -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] {w : Edge I → ℝ} {D c : ℝ} {K : ℕ}

theorem Rows.test {v : Edge I → ℝ} (r : Rows w D) (hc : 0 ≤ c) (h : ∀ e, |v e| ≤ c) :
    |∑ e, w e * v e| ≤ c * D * size I := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ e, w e * c := sum_le_sum fun e _ => by
      rw [abs_mul,abs_of_nonneg (r.1 e)]
      exact mul_le_mul_of_nonneg_left (h e) (r.1 e)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right r.total hc).trans_eq (by ring)

theorem Rows.ends (r : Rows w D) (p : Site I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ e, w e * (p (left e) + p (right e)) ≤ D * ∑ i, p i := by
  simp only [left,right,mul_add,Finset.sum_add_distrib,Fintype.sum_prod_type,
    Fintype.sum_bool]
  rw [sum_comm (f := fun i j => w (i,j) * p (true,j)),add_comm _ (∑ _ : I, _)]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (r.2.2 i) (hp _)
  · refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (r.2.1 i) (hp _)

theorem Rows.near {v : Edge I → ℝ} (r : Rows w D) {f : Edge I}
    (hfar : ∀ e, Apart e f → v e = 0) (hc : 0 ≤ c) (h : ∀ e, |v e| ≤ c) :
    |∑ e, w e * v e| ≤ 2 * D * c := by
  classical
  refine (abs_sum_le_sum_abs ..).trans ?_
  have b (e : Edge I) :
      |w e * v e| ≤ ((if e.1 = f.1 then w e else 0) + (if e.2 = f.2 then w e else 0)) * c := by
    have a := r.1 e
    rw [abs_mul,abs_of_nonneg a]
    by_cases x : e.1 = f.1
    · rw [ite_eq_left x]
      apply mul_le_mul _ (h _) (abs_nonneg _) _
      · split <;> linarith
      · split <;> linarith
    rw [ite_eq_right x,zero_add]
    by_cases y : e.2 = f.2
    · rw [ite_eq_left y]; exact mul_le_mul_of_nonneg_left (h _) a
    simp [hfar e ⟨x,y⟩,y]
  refine (sum_le_sum (s:=univ) (fun e _ => b e)).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_right _ hc
  simp only [Fintype.sum_prod_type]
  rw [sum_comm (f:=fun i j => if i = f.1 then w (i,j) else 0)]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  linarith [r.2.1 f.1,r.2.2 f.2]

variable [DecidableEq I]

theorem leak_bound (u : Vec (Basis I K)) (e : Edge I) :
    Leak u e ≤ 2 * ∑ s, (u s)^2 * (atom (s (left e)) + atom (s (right e))) := by
  simp only [Leak,mass,sub_mulVec,one_mulVec,Pi.sub_apply,P,bond_diag,
    mulVec_diagonal,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h : 1 - good (view e s) ≤ 2 * (atom (s (left e)) + atom (s (right e))) := by
    have a := atom_gap (s (left e))
    have b := atom_gap (s (right e))
    unfold defect at a b
    dsimp [good,view]
    rcases OK (s (left e)) with l|l <;> rcases OK (s (right e)) with k|k <;>
      rw [l,k] <;> linarith
  have t := mul_le_mul_of_nonneg_left h (sq_nonneg (u s))
  rcases good_cases (view e s) with m|m <;> rw [m] at t ⊢ <;> linarith

theorem Rows.leak (r : Rows w D) (u : Vec (Basis I K)) :
    ∑ e, w e * Leak u e ≤ 2 * D * cost u := by
  refine (sum_le_sum (s:=univ) fun e _ =>
    mul_le_mul_of_nonneg_left (leak_bound u e) (r.1 e)).trans ?_
  simp only [cost_formula, Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  have h := r.ends (fun i => atom (s i)) (fun _ => atom_nonneg _)
  have a := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (u s)))
  simp only [Finset.mul_sum] at a
  refine le_trans (le_of_eq ?_) (le_trans a (le_of_eq ?_))
  all_goals exact sum_congr rfl fun _ _ => by ring

theorem Rows.root (r : Rows w D) (u : Vec (Basis I K)) (t : ℝ) :
    t * (∑ e, w e * err u e) ≤ t^2 * (D * size I) + 2 * D * cost u := by
  have h : ∀ e, t * err u e ≤ t^2 + Leak u e := by
    intro e
    nlinarith [err_sq u e,sq_nonneg (t - err u e)]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ e, w e * (t^2 + Leak u e) :=
      sum_le_sum fun e _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h e) (r.1 e)
    _ ≤ _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
      rw [mul_comm (t^2)]
      exact add_le_add (mul_le_mul_of_nonneg_right r.total (sq_nonneg _)) (r.leak u)

end HH
