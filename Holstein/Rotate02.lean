module

public import Holstein.Rotate01

/- Local Schrieffer–Wolff rotation and effective two-hop lemmas. -/
@[expose] public section
noncomputable section

/- Sums -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {w : Edge I → ℝ}
   {D t : ℝ} {K : ℕ} {u : Vec (Basis I K)}

omit [DecidableEq I] in
theorem Budget.pos (r : Budget w D) : 0 < D := zero_lt_one.trans_le r.1

theorem sum_test {J : Type} [Fintype J] {a b : J → ℝ} (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (h : ∀ j, |a j| ≤ b j) :
    |∑ j, w j * a j| ≤ ∑ j, w j * b j := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul,abs_of_nonneg (hw j)]
  exact mul_le_mul_of_nonneg_left (h _) (hw j)

theorem Budget.young (r : Budget w D) (hu : mass u = 1) (ht : 0 ≤ t) :
    t * |ev u (kinetic K w)| ≤ 4096 * D^2 * t^2 * size I + cost u / 2 := by
  have h : |ev u (kinetic K w)| ≤ 32 * ∑ e, w e * err u e := by
    simp only [kinetic,ev_sum,ev_smul]
    refine (sum_test w r.2.1.1 (hop_small hu)).trans_eq ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  apply le_trans (mul_le_mul_of_nonneg_left h ht)
  apply le_of_mul_le_mul_left _ (show 0 < 4 * D from by have := r.pos; positivity)
  linarith only [r.2.1.root u (128 * D * t)]

theorem Budget.split (r : Budget w D) (u : Vec (Basis I K)) :
    |ev u (kinetic K w) - 2 * ev u (br (diagonal energy) (rotate K w))| ≤
    32 * D * cost u := by
  simp only [kinetic,rotate,br_sumR,br_smulR,ev_sum,ev_smul,Finset.mul_sum,← sum_sub_distrib]
  have h := sum_test w r.2.1.1 (split_edge u)
  have e : (∑ e, w e * (16 * Leak u e)) = 16 * ∑ e, w e * Leak u e := by
    rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [e] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr 1; exact sum_congr rfl fun _ _ => by ring
  · linarith only [r.2.1.leak u]

theorem Budget.bonus_le (r : Budget w D) (hu : mass u = 1) :
    |ev u (bonus K w)| ≤ 256 * D * size I := by
  simp only [bonus,ev_sum,ev_smul]
  exact r.2.2.test (by norm_num) fun e => by
    simpa only [hu,mul_one] using ((gain_bound K).bond' e).expect u

theorem total_bound (hu : mass u = 1) : |ev u (diagonal total)| ≤ 2 * size I := by
  have a (s : Basis I K) : |total s| ≤ 2 * size I := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    have g (x : Site I) : |charge (s x)| ≤ 1 := by
      unfold charge; split <;> simp
    exact (sum_le_sum (s:=univ) (fun x _ => g x)).trans_eq (by simp [Site,size])
  have b := Bnd.diag (mul_nonneg (by norm_num) (size_nn I)) a
  simpa only [hu,mul_one] using b.expect u

theorem Budget.bracket (r : Budget w D) (hu : mass u = 1) :
    |ev u (br (kinetic K w) (rotate K w)) - ev u (bonus K w)| ≤
      2048 * D * ∑ f, w f * err u f := by
  let v := fun (f e : Edge I) =>
    ev u (br (JW e (hop K)) (JW f (liftOp K))) -
      (if e = f then ev u (bond e (gain K)) else 0)
  have h (f : Edge I) :
      |∑ e, w e * v f e| ≤ 2048 * D * err u f := by
    have a (e : Edge I) (he : Apart e f) : v f e = 0 := by
      have hne : e ≠ f := fun h => he.1 (congrArg Prod.fst h)
      simp only [v,br,JW_comm he (hop_odd _) (lift_odd _),sub_self,ev_zero,
        ite_eq_right hne]
    exact (r.2.1.near a (mul_nonneg (by norm_num) (err_nonneg u f))
      (fun e => bracket_error hu e f)).trans_eq (by ring)
  have g := sum_test w r.2.1.1 h
  have b : ∀ f : Edge I, ∑ e, w e * v f e =
      ev u (br (kinetic K w) (JW f (liftOp K))) - w f * ev u (bond f (gain K)) := by
    intro f
    simp only [v,kinetic,br_sumL,br_smulL,ev_sum,ev_smul,mul_sub,Finset.sum_sub_distrib,
      mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  simp_rw [b] at g
  refine le_trans (le_of_eq ?_) (g.trans_eq ?_)
  · simp only [rotate,bonus,br_sumR,br_smulR,ev_sum,ev_smul,← Finset.sum_sub_distrib]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  · rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem Budget.remainder (r : Budget w D) (hu : mass u = 1) :
    |ev u (br (bonus K w) (rotate K w))| ≤ 16384 * D^2 * size I := by
  let v := fun (f e : Edge I) => ev u (br (bond e (gain K)) (JW f (liftOp K)))
  have h (f : Edge I) : |∑ e, (w e)^2 * v f e| ≤ 16384 * D := by
    have a (e : Edge I) (he : Apart e f) : v f e = 0 := by
      simp only [v,br,gain_far he,sub_self,ev_zero]
    have b (e : Edge I) : |v f e| ≤ 8192 := by
      have g := (gain_bound K).bond' e
      have l := (lift_bound K).JW' f
      exact (((g.mul l).sub (l.mul g)).expect u).trans_eq (by rw [hu]; norm_num)
    exact (r.2.2.near a (by norm_num) b).trans_eq (by ring)
  simp only [rotate,bonus,br_sumR,br_smulR,br_sumL,br_smulL,ev_sum,ev_smul]
  exact (r.2.1.test (by have := r.pos; positivity) h).trans_eq (by ring)

end HH

/- Flow -/
open Finset Filter Topology
namespace HH

open Matrix

def flow {I : Type} [Fintype I] [DecidableEq I] (K : ℕ) (w : Edge I → ℝ)
    (s h x : ℝ) :=
  diagonal energy - x • kinetic K w - (s - x^2) • bonus K w - (s*h) • diagonal total

def costC (D : ℝ) := 2 * (4096 * D^2 + 516 * D + 1)
def slopeC (D : ℝ) := 32 * D * costC D + 4096 * D * (D + 2 * D * costC D) +
    32768 * D^2

theorem costC_pos {D : ℝ} (h : 0 < D) : 0 < costC D := by unfold costC; positivity
theorem slopeC_pos {D : ℝ} (h : 0 < D) : 0 < slopeC D := by
  have := costC_pos h; unfold slopeC; positivity

variable {I : Type} [Fintype I] [DecidableEq I] {w : Edge I → ℝ} {D s h x t : ℝ}
    {K : ℕ} {u : Vec (Basis I K)}

theorem flow_T (K : ℕ) (w : Edge I → ℝ) (s h x : ℝ) : (flow K w s h x)ᵀ = flow K w s h x := by
  simp only [flow,diagonal_transpose,transpose_sub,transpose_smul,kinetic_T,bonus_T]

theorem flow_value (u : Vec (Basis I K)) (w : Edge I → ℝ) (s h x : ℝ) :
    ev u (flow K w s h x) = cost u - x * ev u (kinetic K w) -
      (s-x^2) * ev u (bonus K w) - (s*h) * ev u (diagonal total) := by
  simp only [flow,ev_sub,ev_smul,cost]

theorem vacuum_kin (s : Basis I K) (w : Edge I → ℝ) : kinetic K w s s = 0 := by
  simp only [kinetic,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum_eq_zero
  intro e _
  apply mul_eq_zero_of_right
  by_contra h
  have p := (hop_info (JW_ne h).2).1
  have q : |par (view e s).1| = 1 := sign_abs _
  rw [show par (view e s).1 = 0 by linarith,abs_zero] at q
  norm_num at q

theorem flow_perturb (r : Budget w D) (hu : mass u = 1) (hh : |h| ≤ D)
    (hs : s ∈ Set.Icc 0 (t^2)) (hx : x ∈ Set.Icc 0 t) :
    |(s-x^2) * ev u (bonus K w)| + |(s*h) * ev u (diagonal total)| ≤
      258 * D * t^2 * size I := by
  have a : |s-x^2| ≤ t^2 := abs_le.mpr (by
    constructor <;> linarith [hs.1,hs.2,sq_nonneg x,pow_le_pow_left₀ hx.1 hx.2 2])
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hs.1]
  exact (add_le_add (mul_le_mul a (r.bonus_le hu) (abs_nonneg _) (sq_nonneg t))
    (mul_le_mul (mul_le_mul hs.2 hh (abs_nonneg _) (sq_nonneg t))
       (total_bound hu) (abs_nonneg _) (mul_nonneg (sq_nonneg t) r.pos.le))).trans_eq (by ring)

theorem flow_cost_of (r : Budget w D) (hh : |h| ≤ D)
    (hs : s ∈ Set.Icc 0 (t^2)) (hx : x ∈ Set.Icc 0 t)
    (hu : mass u = 1) {v : Vec (Basis I K)} (hv : mass v = 1)
    (vc : cost v ≤ t^2 * size I) (kv : ev v (kinetic K w) = 0)
    (l : ev u (flow K w s h x) ≤ ev v (flow K w s h x)) : cost u ≤ costC D * t^2 * size I := by
  rw [flow_value,flow_value,kv] at l
  have h₁ := flow_perturb r hu hh hs hx
  have h₂ := flow_perturb r hv hh hs hx
  have h₃ : x * ev u (kinetic K w) ≤ 4096 * D^2 * t^2 * size I + cost u / 2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hx.1).trans
      ((mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)).trans
        (r.young hu (hx.1.trans hx.2)))
  unfold costC
  linarith only [vc,l,h₁,h₂,h₃,le_abs_self ((s-x^2) * ev u (bonus K w)),
    le_abs_self ((s*h) * ev u (diagonal total)),
    neg_le_abs ((s-x^2) * ev v (bonus K w)), neg_le_abs ((s*h) * ev v (diagonal total))]

theorem slope_of_stationarity (r : Budget w D)
    (hs : s ∈ Set.Icc 0 (t^2)) (hx : x ∈ Set.Icc 0 t)
    (hu : mass u = 1) (hc : cost u ≤ costC D * t^2 * size I)
    (z : ev u (br (flow K w s h x) (rotate K w)) = 0) :
    |ev u (kinetic K w) - 2 * x * ev u (bonus K w)| ≤ slopeC D * t^2 * size I := by
  simp only [flow,br_subL,br_smulL,global_charge,smul_zero,sub_zero,ev_sub,ev_smul] at z
  let p := ev u (br (diagonal energy) (rotate K w))
  let q := ev u (br (kinetic K w) (rotate K w)) - ev u (bonus K w)
  let b := ev u (br (bonus K w) (rotate K w))
  have hd := r.pos
  have ht := hx.1.trans hx.2
  have a : |ev u (kinetic K w) - 2 * p| ≤ 32 * D * (costC D * t^2 * size I) :=
    (r.split u).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have k : |x*q| ≤ 2048 * D * (t^2 * (D * size I) + 2 * D * (costC D * t^2 * size I)) := by
    rw [abs_mul,abs_of_nonneg hx.1]
    refine (mul_le_mul hx.2 (r.bracket hu) (abs_nonneg _) ht).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((r.2.1.root u t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity)))) (by positivity)
  have j : |(s-x^2)*b| ≤ t^2 * (16384 * D^2 * size I) := by
    rw [abs_mul]
    have a : |s-x^2| ≤ t^2 := abs_le.mpr (by
      constructor <;> linarith [hs.1,hs.2,sq_nonneg x,pow_le_pow_left₀ hx.1 hx.2 2])
    exact mul_le_mul a (r.remainder hu) (abs_nonneg _) (sq_nonneg t)
  unfold slopeC
  unfold p at a
  unfold q at k
  unfold b at j
  rw [abs_le] at a k j ⊢
  constructor <;> linarith only [a.1,a.2,k.1,k.2,j.1,j.2,z]

end HH

/- Compare -/
open Finset Filter Topology
namespace HH

open Matrix

theorem subdivide (f : ℝ → ℝ) {C l r δ : ℝ} (hlr : l ≤ r) (hδ : 0 < δ)
    (h : ∀ x ∈ Set.Icc l r, ∀ y ∈ Set.Icc l r, x ≤ y → y-x ≤ δ →
      f y - f x ≤ (y-x)*C) :
    f r - f l ≤ (r-l)*C := by
  have aux (n : ℕ) : ∀ x ∈ Set.Icc l r, ∀ y ∈ Set.Icc l r, x ≤ y → y-x ≤ (n:ℝ)*δ →
      f y - f x ≤ (y-x)*C := by
    induction n with
    | zero =>
      intro x hx y hy a b
      simp only [Nat.cast_zero,zero_mul] at b
      have : x = y := by linarith
      simp [this]
    | succ n ih =>
      intro x hx y hy a b
      by_cases e : y-x ≤ δ
      · exact h x hx y hy a e
      have g : x ≤ y-δ := by linarith
      have hy' : y-δ ∈ Set.Icc l r := ⟨hx.1.trans g,by linarith [hy.2]⟩
      have p := ih x hx (y-δ) hy' g (by push_cast at b; linarith)
      have q := h (y-δ) hy' y hy (by linarith) (by linarith)
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-l)/δ)
  exact aux n l ⟨le_rfl,hlr⟩ r ⟨hlr,le_rfl⟩ hlr ((div_lt_iff₀ hδ).mp hn).le

variable {I : Type} [Fintype I] [DecidableEq I] {w : Edge I → ℝ} {D s h x y t : ℝ}
    {K : ℕ} {u : Vec (Basis I K)}

def score (w : Edge I → ℝ) (h : ℝ) (u : Vec (Basis I K)) :=
  ev u (bonus K w) + h * ev u (diagonal total)

theorem zero_value (u : Vec (Basis I K)) (w : Edge I → ℝ) (s h : ℝ) :
    ev u (flow K w s h 0) = cost u - s * score w h u := by
  rw [flow_value,score];ring

theorem end_value (u : Vec (Basis I K)) (w : Edge I → ℝ) (t s h : ℝ) :
    ev u (flow K w s h t) = ev u (ham K w t (t^2*h)) + (t^2-s) * score w h u := by
  simp only [flow_value,ham,ev_sub,ev_smul,cost,score]
  ring

end HH

/- Strong -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {w : Edge I → ℝ}
    {K : ℕ} {D ε t h : ℝ} {u : Vec (Basis I K)}

def points (w : Edge I → ℝ) (h : ℝ) (u : Vec (Basis I K)) :=
  (∑ e, (w e)^2 * ev u (bond e (spinGain K))) + h * ev u (diagonal total)

theorem points_close (r : Budget w D) (h : ℝ) (hu : mass u = 1)
    (b : Bnd (gain K - J • spinGain K) ε) :
    |score w (J*h) u - J * points w h u| ≤ ε * D * size I := by
  have hz (e : Edge I) :
      |ev u (bond e (gain K)) - J * ev u (bond e (spinGain K))| ≤ ε := by
    have a := (b.bond' e).expect u
    have p : bond e (gain K - J • spinGain K) =
        bond e (gain K) - J • bond e (spinGain K) := by
      rw [← bond_smul]
      ext i j
      by_cases h : put e i (view e j) = j <;> simp [bond,embed,h]
    simpa only [p,ev_sub,ev_smul,hu,mul_one] using a
  have a := r.2.2.test b.1 hz
  refine le_trans (le_of_eq ?_) a
  congr 1
  simp only [score,points,bonus,ev_sum,ev_smul,mul_add,mul_sub,sum_sub_distrib]
  rw [Finset.mul_sum,show (∑ e, w e ^ 2 * (J * ev u (bond e (spinGain K)))) =
    ∑ e, J * (w e ^ 2 * ev u (bond e (spinGain K))) from sum_congr rfl fun _ _ =>
    mul_left_comm ..]
  ring

end HH
