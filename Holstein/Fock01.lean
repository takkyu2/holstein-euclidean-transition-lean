module

public import Holstein.Specification
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- Full-Fock displaced oscillator and grand-canonical trace foundations. -/
@[expose] public section
noncomputable section

/- Oscillator -/
open Finset Filter Topology
namespace HH

open Real

theorem pol_next (j n : ℕ) : pol j (n+1) = pol j n + (j : ℝ) * pol (j-1) n := by
  induction j generalizing n with
  | zero => simp [pol]
  | succ j ih =>
    rw [pol, pol, ih n]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have aux : (n:ℝ) * (pol j n - pol j (n-1)) =
        j * (pol j n + pol (j-1) n) := by
      have h : (n:ℝ) * (pol j n - pol j (n-1)) =
          n * ((j:ℝ) * pol (j-1) (n-1)) := by
        cases n with
        | zero => simp
        | succ n => rw [Nat.succ_sub_one, ih n]; ring
      rw [h]
      cases j with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one, pol]; ring
    linarith

theorem pol_swap (j n : ℕ) : pol j n = (-1 : ℝ) ^ (j+n) * pol n j := by
  induction j generalizing n with
  | zero =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show pol (n+1) 0 = _ from pol.eq_2 .., Nat.zero_add, pow_succ, Nat.cast_zero, zero_mul, zero_sub]
      simpa [pol.eq_1] using ih
  | succ j ih =>
    rw [pol, pol_next n j, ih n, ih (n-1), Nat.succ_add, pow_succ]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.add_succ, pow_succ]
      ring

theorem shift_swap (s : Bool) (j n : ℕ) : shift s j n = shift (!s) n j := by
  suffices a : ∀ i k, shift false i k = shift true k i by
    cases s
    · exact a j n
    · exact (a n j).symm
  intro i k
  simp only [shift, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pol_swap i k, Nat.add_comm, mul_comm (√(k.factorial : ℝ))]

private def orth (j k : ℕ) : Prop :=
  HasSum (fun n => pol j n * pol k n / (n.factorial : ℝ))
    (if j = k then (j.factorial : ℝ) * exp 1 else 0)

private theorem orth_flip {j k : ℕ} (h : orth j k) : orth k j := by
  unfold orth at *
  by_cases h' : j = k
  · subst k; exact h
  · simpa only [h', Ne.symm h', ↓reduceIte, mul_comm (pol k _)] using h

private theorem orth_step {j k : ℕ} (a : orth j k) (b : orth j (k-1)) :
    orth (j+1) k := by
  unfold orth at *
  have lift := a.add (b.mul_left (k : ℝ))
  have aux : HasSum (fun n : ℕ => (n : ℝ) * pol j (n-1) * pol k n / (n.factorial : ℝ))
      ((if j = k then (j.factorial : ℝ) * exp 1 else 0) +
        (k : ℝ) * (if j = k-1 then (j.factorial : ℝ) * exp 1 else 0)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    convert lift using 1
    funext n
    rw [pol_next k, Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
    have h : (↑(n+1) : ℝ) ≠ 0 := by positivity
    field_simp
  convert aux.sub a using 1
  · funext n; rw [pol]; ring
  · cases k with
    | zero => simp
    | succ k =>
      by_cases eq : j = k
      · subst k; simp [Nat.factorial_succ]; ring
      · simp [eq]

private theorem orth_all (j k : ℕ) : orth j k := by
  induction j generalizing k with
  | zero =>
    induction k with
    | zero =>
      have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
      simpa [orth, pol, Real.exp_eq_exp_ℝ] using h
    | succ k ih => exact orth_flip (orth_step (orth_flip ih) (orth_flip ih))
  | succ j ih => exact orth_step (ih _) (ih _)

theorem shift_orth (s : Bool) (j k : ℕ) :
    HasSum (fun n => shift s j n * shift s k n) (if j = k then (1:ℝ) else 0) := by
  let c := (if s then (-1:ℝ)^(j+k) else 1) * exp (-1) /
    (√(j.factorial : ℝ) * √(k.factorial : ℝ))
  have h := orth_all j k
  unfold orth at h
  convert h.mul_left c using 1
  · funext n
    have hfac : (0 : ℝ) < n.factorial := by positivity
    have e : exp (-1) = exp (-1/2) * exp (-1/2) := by rw [← exp_add]; norm_num
    have b : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    dsimp [shift, c]
    rw [e, pow_add, pow_add, pow_add]
    have hf := Real.sq_sqrt hfac.le
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      field_simp <;> rw [hf]
    all_goals try rw [b]
    all_goals ring
  · by_cases h : j = k
    · subst k
      have b : (-1:ℝ)^(j+j) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp only [c, b, ite_self, one_mul, ↓reduceIte, ← sq,
        Real.sq_sqrt (by positivity : (0:ℝ) ≤ j.factorial), exp_neg]
      field_simp
    · simp [h]

theorem shift_lower (s : Bool) (j n : ℕ) :
    √(↑(n+1) : ℝ) * shift s j (n+1) =
    (if s then -1 else 1) * shift s j n + √(j : ℝ) * shift s (j-1) n := by
  have a : (0:ℝ) < ↑(n+1) := by positivity
  simp only [shift, pol_next j n, Nat.factorial_succ n, Nat.cast_mul, Real.sqrt_mul a.le]
  cases j with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_zero, pow_succ, Real.sqrt_zero, zero_mul, add_zero]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp
  | succ j =>
    have b : (0:ℝ) < ↑(j.succ) := by positivity
    simp only [Nat.succ_sub_one, Nat.factorial_succ j, Nat.cast_mul, Real.sqrt_mul b.le,
      Nat.succ_add, Nat.add_succ, pow_succ]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;>
      rw [Real.sq_sqrt b.le] <;> ring

theorem square_sum (s : Bool) (j : ℕ) : HasSum (fun n => (shift s j n)^2) 1 := by
  simpa [sq] using shift_orth s j j

theorem shift_column (s : Bool) (j k : ℕ) :
    HasSum (fun n => shift s n j * shift s n k) (if j = k then (1:ℝ) else 0) := by
  simpa only [shift_swap s] using (shift_orth (!s) j k :
    HasSum (fun n => shift (!s) j n * shift (!s) k n) _)

end HH

/- Virtual -/
open Finset Filter Topology
namespace HH

open Real

theorem Δ_gt : 1 < Δ := Real.one_lt_exp_iff.mpr (by norm_num)
theorem J_pos : 0 < J := by
  have : 0 < 1 - exp (-2) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold J
  positivity

private theorem series (x : ℝ) :
    HasSum (fun j : ℕ => x^j / (j.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _

theorem shift_pair (s t : Bool) (n : ℕ) :
    shift s 0 n * shift t 0 n =
    exp (-1) * ((if s = t then (1:ℝ) else -1)^n / (n.factorial : ℝ)) := by
  have h : exp (-1) = exp (-1/2) * exp (-1/2) := by rw [← exp_add]; norm_num
  have p : (0:ℝ) < n.factorial := by positivity
  have hn : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  cases s <;> cases t <;> simp [shift, pol, h] <;>
    field_simp <;> rw [sq_sqrt p.le]
  rw [hn, one_mul]

theorem pair_vacuum : pairW 0 0 = exp (-2) := by
  unfold pairW
  simp only [shift_pair, Bool.true_eq_false, ↓reduceIte]
  rw [((series (-1)).mul_left (exp (-1))).tsum_eq, ← exp_add]
  norm_num

private def kernel (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  x^p.1 / (p.1.factorial : ℝ) * (x^p.2 / (p.2.factorial : ℝ)) /
    (1 + p.1 + p.2)

private theorem ker_sum (x : ℝ) (hx : x ≠ 0) :
    HasSum (kernel x) ((exp (x+x) - 1)/(x+x)) := by
  have sn : Summable (fun j : ℕ => ‖x^j / (j.factorial : ℝ)‖) := by
    simpa only [Real.norm_eq_abs] using (series x).summable.abs
  have hprod := summable_mul_of_summable_norm sn sn
  have hs : Summable (kernel x) := by
    refine Summable.of_norm_bounded hprod.abs fun p => ?_
    unfold kernel
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 1+(p.1:ℝ)+p.2)]
    rw [Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) p.1, Nat.cast_nonneg (α:=ℝ) p.2])
  suffices ht : ∑' p, kernel x p = (exp (x+x) - 1)/(x+x) by rw [← ht]; exact hs.hasSum
  let e : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ := HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hs' : Summable (fun i => kernel x (e i)) := e.summable_iff.mpr hs
  rw [← e.tsum_eq (kernel x), hs'.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  have a := (((hasSum_nat_add_iff' 1).mpr (series (x+x))).div_const (x+x)).tsum_eq
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at a
  rw [← a]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  change (∑ ij : ↥(antidiagonal n), kernel x (ij : ℕ × ℕ)) = _
  refine (Finset.sum_finset_coe (kernel x) (antidiagonal n)).trans ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => kernel x (i,j)), pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have h : x+x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hx
  rw [mul_div_right_comm, mul_div_cancel_right₀ _ h, add_pow, div_eq_mul_inv _ (↑(n+1) * (n.factorial:ℝ)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have hc : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hf : (0:ℝ) < n.factorial := by positivity
  have hg : (0:ℝ) < k.factorial := by positivity
  have hl : (0:ℝ) < (n-k).factorial := by positivity
  have ht : (1:ℝ)+k+↑(n-k) = ↑(n+1) := by rw [Nat.cast_sub hk']; push_cast; ring
  dsimp [kernel]
  rw [ht]
  field_simp
  linear_combination -hc

theorem prop_sum (s t : Bool) :
    HasSum (prop s t) (if s = t then Δ * J else J) := by
  let x : ℝ := if s = t then 1 else -1
  have hx : x ≠ 0 := by unfold x; split <;> norm_num
  convert (ker_sum x hx).mul_left (exp (-2)) using 1
  · funext p
    dsimp [prop, amp, kernel, x]
    rw [mul_mul_mul_comm, shift_pair, shift_pair]
    simp only [show (!s) = (!t) ↔ s = t from by simp]
    rw [show exp (-2) = exp (-1) * exp (-1) by rw [← exp_add]; norm_num]
    ring
  · dsimp [x, J, Δ]
    split
    · norm_num
      rw [Real.exp_neg]
      have h := Real.exp_pos 2
      field_simp
    · norm_num
      ring

end HH

/- Forms -/
open Finset Filter Topology
namespace HH

open Matrix

def len {I : Type} [Fintype I] (u : Vec I) := Real.sqrt (mass u)

def Bnd {I : Type} [Fintype I] (A : Op I) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u, len (A *ᵥ u) ≤ c * len u

variable {I : Type} [Fintype I] {u v : Vec I} {A B : Op I} {c d : ℝ}

theorem mass_nonneg (u : Vec I) : 0 ≤ mass u := sum_nonneg fun _ _ => sq_nonneg _
theorem len_nonneg (u : Vec I) : 0 ≤ len u := Real.sqrt_nonneg _
theorem len_sq (u : Vec I) : len u ^ 2 = mass u := Real.sq_sqrt (mass_nonneg _)
theorem len_one (h : mass u = 1) : len u = 1 := by simp [len,h]
theorem mass_dot (u : Vec I) : mass u = u ⬝ᵥ u := by simp only [mass, sq, dotProduct]

theorem cs (u v : Vec I) : |u ⬝ᵥ v| ≤ len u * len v := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _) (len_nonneg _))
  rw [sq_abs, mul_pow, len_sq, len_sq]
  exact sum_mul_sq_le_sq_mul_sq univ u v

theorem len_add (u v : Vec I) : len (u + v) ≤ len u + len v := by
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _) (len_nonneg _))
  rw [len_sq, add_sq, len_sq, len_sq, mass_dot, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm v u, mass_dot, mass_dot]
  linarith [(le_abs_self _).trans (cs u v)]

theorem len_neg (u : Vec I) : len (-u) = len u := by simp [len,mass]

theorem len_smul (c : ℝ) (u : Vec I) : len (c • u) = |c| * len u := by
  simp only [len, mass, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem dot_sum {J : Type} (s : Finset J) (f : J → Vec I) (u : Vec I) :
    u ⬝ᵥ (∑ j ∈ s, f j) = ∑ j ∈ s, u ⬝ᵥ f j := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [sum_comm]

theorem ev_sub (u : Vec I) (A B : Op I) : ev u (A-B) = ev u A - ev u B := by
  rw [ev, sub_mulVec, dotProduct_sub]; rfl
theorem ev_smul (u : Vec I) (r : ℝ) (A : Op I) : ev u (r • A) = r * ev u A := by
  rw [ev, smul_mulVec, dotProduct_smul]; rfl
theorem ev_sum {J : Type} (u : Vec I) (s : Finset J) (f : J → Op I) :
    ev u (∑ j ∈ s, f j) = ∑ j ∈ s, ev u (f j) := by rw [ev, sum_mulVec, dot_sum]; rfl
theorem ev_mul (u : Vec I) (A B : Op I) : ev u (A * B) = (Aᵀ *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
  rw [ev, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem Bnd.of_sq (hc : 0 ≤ c) (h : ∀ u, mass (A *ᵥ u) ≤ c^2 * mass u) : Bnd A c := by
  refine ⟨hc, fun u => le_of_sq_le_sq ?_ (mul_nonneg hc (len_nonneg _))⟩
  rw [len_sq, mul_pow, len_sq]
  exact h _

theorem Bnd.sq (h : Bnd A c) (u : Vec I) : mass (A *ᵥ u) ≤ c^2 * mass u := by
  rw [← len_sq, ← len_sq, ← mul_pow]
  exact pow_le_pow_left₀ (len_nonneg _) (h.2 u) _

theorem Bnd.test (h : Bnd A c) (u v : Vec I) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ c * len u * len v :=
  (cs _ _).trans ((mul_le_mul_of_nonneg_left (h.2 v) (len_nonneg u)).trans_eq (by ring))

theorem Bnd.of_test (hc : 0 ≤ c) (h : ∀ u v, |u ⬝ᵥ (A *ᵥ v)| ≤ c * len u * len v) :
    Bnd A c := by
  refine ⟨hc, fun v => ?_⟩
  rcases (len_nonneg (A *ᵥ v)).eq_or_lt with hz|hp
  · exact hz.ge.trans (mul_nonneg hc (len_nonneg v))
  apply le_of_mul_le_mul_left _ hp
  rw [← _root_.sq, len_sq, mass_dot, ← mul_assoc, mul_comm _ c]
  exact (le_abs_self _).trans (h _ _)

theorem Bnd.T (h : Bnd A c) : Bnd Aᵀ c := by
  refine of_test h.1 fun u v => ?_
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, mul_right_comm]
  exact h.test _ _

theorem Bnd.mono (h : Bnd A c) (hcd : c ≤ d) : Bnd A d :=
  ⟨h.1.trans hcd, fun u => (h.2 u).trans (mul_le_mul_of_nonneg_right hcd (len_nonneg _))⟩

theorem Bnd.add (ha : Bnd A c) (hb : Bnd B d) : Bnd (A+B) (c+d) := by
  refine ⟨add_nonneg ha.1 hb.1, fun u => ?_⟩
  rw [add_mulVec, add_mul]
  exact (len_add _ _).trans (add_le_add (ha.2 _) (hb.2 _))

theorem Bnd.mul (ha : Bnd A c) (hb : Bnd B d) : Bnd (A*B) (c*d) := by
  refine ⟨mul_nonneg ha.1 hb.1, fun u => ?_⟩
  rw [← mulVec_mulVec, mul_assoc]
  exact (ha.2 _).trans (mul_le_mul_of_nonneg_left (hb.2 _) ha.1)

theorem Bnd.smul (ha : Bnd A c) (r : ℝ) : Bnd (r • A) (|r| * c) := by
  refine ⟨mul_nonneg (abs_nonneg _) ha.1, fun u => ?_⟩
  rw [smul_mulVec, len_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha.2 _) (abs_nonneg _)

theorem Bnd.zero : Bnd (0 : Op I) 0 := by
  exact ⟨le_rfl, fun u => by simp [len,mass]⟩

theorem Bnd.sum {J : Type} {s : Finset J} {f : J → Op I} {g : J → ℝ}
    (h : ∀ j ∈ s, Bnd (f j) (g j)) : Bnd (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bnd.zero (I:=I))
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Bnd.expect (h : Bnd A c) (u : Vec I) : |ev u A| ≤ c * mass u := by
  simpa only [ev, mul_assoc, ← _root_.sq, len_sq] using h.test u u

variable [DecidableEq I]

theorem Bnd.one : Bnd (1 : Op I) 1 := ⟨zero_le_one, fun _ => by simp⟩

theorem Bnd.diag {d : I → ℝ} (hc : 0 ≤ c) (h : ∀ i, |d i| ≤ c) :
    Bnd (diagonal d) c := by
  refine Bnd.of_sq hc fun u => ?_
  simp only [mass, mulVec_diagonal, mul_pow, Finset.mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem ev_diag (u : Vec I) (d : I → ℝ) :
    ev u (diagonal d) = ∑ i, d i * (u i)^2 := by
  simp only [ev, dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun _ _ => by ring

end HH

/- Embed -/
open Finset Filter Topology
namespace HH

open Matrix

structure Coord {I U : Type} (get : I → U) (put : I → U → I) : Prop where
  put_get : ∀ i, put i (get i) = i
  get_put : ∀ i a, get (put i a) = a
  put_put : ∀ i a b, put (put i a) b = put i b

namespace Coord

variable {I U : Type} {g : I → U} {p : I → U → I}
    (l : Coord g p)
include l

theorem inj (i : I) : Function.Injective (p i) :=
  Function.LeftInverse.injective (g := g) (l.get_put i)

theorem refl {i j : I} : p i (g j) = j ↔ p j (g i) = i := by
  constructor <;> intro h <;> rw [← h,l.put_put,l.put_get]

variable [DecidableEq I]

theorem trans (A : Op U) : (embed g p A)ᵀ = embed g p Aᵀ := by
  ext i j
  simp only [transpose_apply,embed,of_apply]
  exact if_congr l.refl rfl rfl

theorem diag [DecidableEq U] (d : U → ℝ) :
    embed g p (diagonal d) = diagonal (fun i => d (g i)) := by
  ext i j
  simp only [embed,of_apply,diagonal_apply]
  by_cases e : i = j
  · subst i; simp [l.put_get]
  · rw [ite_eq_right e]
    split
    next h =>
      exact ite_eq_right fun w => e (by rw [← w,l.put_get] at h; exact h)
    · rfl

theorem one [DecidableEq U] : embed g p 1 = 1 := by
  simpa using l.diag (fun _ => (1:ℝ))

variable [Fintype U] [Fintype I]

theorem app (A : Op U) (u : Vec I) (i : I) :
    (embed g p A *ᵥ u) i = (A *ᵥ fun a => u (p i a)) (g i) := by
  unfold mulVec dotProduct
  simp only [embed,of_apply]
  rw [← sum_subset (subset_univ (univ.image (p i))) (f := fun j =>
    (if p i (g j) = j then A (g i) (g j) else 0) * u j) (by
      intro j _ hj
      rw [ite_eq_right fun h => hj (mem_image.mpr ⟨_, mem_univ _, h⟩), zero_mul])]
  rw [sum_image (l.inj i).injOn]
  simp only [l.get_put, ↓reduceIte]

theorem mul (A B : Op U) : embed g p (A * B) = embed g p A * embed g p B := by
  apply Matrix.mulVec_injective
  funext u i
  simp only [← mulVec_mulVec, l.app, l.get_put, l.put_put]

theorem bound {A : Op U} {c : ℝ} (h : Bnd A c) : Bnd (embed g p A) c := by
  refine Bnd.of_sq h.1 fun u => ?_
  let f := fun i a => u (p i a)
  have loc (i : I) :
      (∑ a : U, ((embed g p A *ᵥ u) (p i a))^2) ≤ c^2 * ∑ a, u (p i a)^2 := by
    simpa only [l.app, l.get_put, l.put_put, mass, f] using h.sq (f i)
  have repl (F : I → ℝ) : ∑ i, ∑ a, F (p i a) = (Fintype.card U:ℝ) * ∑ i, F i := by
    let e : I × U ≃ I × U :=
      ⟨fun q => (p q.1 q.2,g q.1),fun q => (p q.1 q.2,g q.1),
       fun ⟨i,a⟩ => by simp [l.put_put,l.get_put,l.put_get],
       fun ⟨i,a⟩ => by simp [l.put_put,l.get_put,l.put_get]⟩
    have w := e.sum_comp (fun q => F q.1)
    simpa [Fintype.sum_prod_type,e,← Finset.mul_sum] using w
  by_cases he : Nonempty U
  · have w := Finset.sum_le_sum (s:=univ) fun i _ => loc i
    rw [← Finset.mul_sum, repl (fun i => ((embed g p A *ᵥ u) i)^2),
      repl (fun i => u i^2), mul_left_comm] at w
    exact le_of_mul_le_mul_left w (by exact_mod_cast Fintype.card_pos)
  · have : IsEmpty I := ⟨fun i => he ⟨g i⟩⟩
    simp [mass]

theorem prod_app {V : Type} [Fintype V] {j : I → V} {q : I → V → I}
    (r : Coord j q) (hg : ∀ i b, g (q i b) = g i)
    (hj : ∀ i a, j (p i a) = j i) (h : ∀ i a b, q (p i a) b = p (q i b) a)
    (A : Op U) (B : Op V) :
    embed g p A * embed j q B = embed j q B * embed g p A := by
  apply Matrix.mulVec_injective
  funext u i
  simp only [← mulVec_mulVec,l.app,r.app,hg,hj,h]
  simp only [mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

omit l [Fintype U] [Fintype I] in
theorem add (g : I → U) (p : I → U → I) (A B : Op U) :
    embed g p (A+B) = embed g p A + embed g p B := by
  ext i j; by_cases h : p i (g j) = j <;> simp [embed, h]
end Coord

theorem place_law {I U : Type} [DecidableEq I] (i : I) :
    Coord (fun s : I → U => s i) (fun s a => Function.update s i a) :=
  ⟨fun _ => Function.update_eq_self .., fun _ _ => Function.update_self ..,
   fun _ _ _ => Function.update_idem ..⟩

end HH

/- Site -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I U : Type} {e f : Edge I}

@[simp] theorem lr (e f : Edge I) : left e ≠ right f := by simp [left,right]
@[simp] theorem rl (e f : Edge I) : right e ≠ left f := by simp [left,right]

def Off (x : Site I) (e : Edge I) : Prop := x ≠ left e ∧ x ≠ right e

variable [DecidableEq I]
open Function

@[simp] theorem put_L (s : Conf I U) (e : Edge I) (a : U × U) : put e s a (left e) = a.1 :=
  by simp [put]
@[simp] theorem put_R (s : Conf I U) (e : Edge I) (a : U × U) : put e s a (right e) = a.2 :=
  by simp [put]
theorem put_off {x : Site I} (h : Off x e) (s : Conf I U) (a : U × U) :
    put e s a x = s x := by simp [put,h.1,h.2]

theorem bond_law (U : Type) (e : Edge I) :
    Coord (view (U:=U) e) (put e) := by
  refine ⟨fun s => ?_,fun s a => by simp [view],fun s a b => ?_⟩
  · simp [put,view,update_eq_self]
  · funext x
    by_cases h : x = left e
    · simp [h]
    by_cases k : x = right e
    · simp [k]
    simp [put,h,k]

variable [Fintype I] [DecidableEq U] [Fintype U]

theorem loc_comm {x y : Site I} (h : x ≠ y) (A B : Op U) :
    loc x A * loc y B = loc y B * loc x A :=
  (place_law (U:=U) x).prod_app (place_law y)
    (fun _ _ => update_of_ne h ..) (fun _ _ => update_of_ne h.symm ..)
    (fun s a b => by rw [update_comm h]) A B

omit [Fintype U] in
theorem bond_T (e : Edge I) (A : Op (U × U)) : (bond e A)ᵀ = bond e Aᵀ :=
  (bond_law U e).trans A
omit [Fintype U] in
theorem loc_T (x : Site I) (A : Op U) : (loc x A)ᵀ = loc x Aᵀ :=
  (place_law x).trans A
theorem loc_mul (x : Site I) (A B : Op U) : loc x (A*B) = loc x A * loc x B :=
  (place_law x).mul A B
theorem Bnd.bond' {A : Op (U × U)} {c : ℝ} (h : Bnd A c) (e : Edge I) : Bnd (bond e A) c :=
  (bond_law U e).bound h
theorem Bnd.loc' {A : Op U} {c : ℝ} (h : Bnd A c) (x : Site I) : Bnd (loc x A) c :=
  (place_law x).bound h

end HH

/- Tensor -/
open Finset Filter Topology
namespace HH

open Matrix

variable {I U V : Type} [DecidableEq U] [DecidableEq V]

theorem unitM_T (i j : U) : (unitM i j)ᵀ = unitM j i := by
  ext a b; simp [unitM,and_comm]
variable [Fintype U] [Fintype V]

theorem unitM_app (i j : U) (u : Vec U) (a : U) :
    (unitM i j *ᵥ u) a = if a = i then u j else 0 := by
  by_cases h : a = i <;> simp [mulVec,dotProduct,unitM,h]

theorem unitM_bound (i j : U) : Bnd (unitM i j) 1 := by
  refine Bnd.of_sq zero_le_one fun u => ?_
  simp [mass,unitM_app]
  exact single_le_sum (f:=fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem unitM_mul (i j k l : U) :
    unitM i j * unitM k l = if j = k then unitM i l else 0 := by
  apply Matrix.mulVec_injective
  funext u a
  rw [← mulVec_mulVec, unitM_app,unitM_app]
  split_ifs <;> simp_all [unitM_app]

omit [DecidableEq U] [DecidableEq V] in
theorem tensor_app (A : Op U) (B : Op V) (u : Vec (U × V)) (i : U × V) :
    (tensor A B *ᵥ u) i = ∑ x, A i.1 x * (B *ᵥ fun y => u (x,y)) i.2 := by
  simp only [mulVec,dotProduct,tensor,of_apply,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]

omit [DecidableEq U] [DecidableEq V] in
theorem Bnd.tensor' {A : Op U} {B : Op V} {c d : ℝ} (ha : Bnd A c) (hb : Bnd B d) :
    Bnd (tensor A B) (c*d) := by
  refine Bnd.of_sq (mul_nonneg ha.1 hb.1) fun u => ?_
  let v := fun x : U => B *ᵥ fun y => u (x,y)
  rw [mass,Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑ y, c^2 * ∑ x, v x y ^2 := by
        refine sum_le_sum fun y _ => ?_
        simp_rw [tensor_app]
        exact ha.sq (fun x => v x y)
    _ = c^2 * ∑ x, ∑ y, v x y ^2 := by rw [← Finset.mul_sum, sum_comm]
    _ ≤ c^2 * ∑ x, d^2 * ∑ y, (u (x,y))^2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
          hb.sq (fun y => u (x,y))) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_pow, mass, Fintype.sum_prod_type, mul_assoc]

variable [Fintype I] [DecidableEq I]
open Function

theorem tensor_on (e : Edge I) (A B : Op U) :
    bond e (tensor A B) = loc (left e) A * loc (right e) B := by
  apply Matrix.mulVec_injective
  funext u i
  rw [← mulVec_mulVec,bond,(bond_law U e).app, tensor_app]
  unfold loc
  rw [(place_law (left e)).app]
  simp only [(place_law (right e)).app]
  conv_rhs => unfold mulVec dotProduct
  simp only [view,put,update_of_ne (rl e e),mulVec,dotProduct]

omit [Fintype U] in
theorem bond_add (e : Edge I) (A B : Op (U × U)) :
    bond e (A+B) = bond e A + bond e B := Coord.add ..
omit [Fintype U] in
theorem loc_add (x : Site I) (A B : Op U) :
    loc x (A+B) = loc x A + loc x B := Coord.add ..
omit [Fintype U] in
theorem loc_diag (x : Site I) (d : U → ℝ) :
    loc x (diagonal d) = diagonal (fun s => d (s x)) := (place_law x).diag _
end HH

/- Phonon -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K : ℕ}

def packet (s : Bool) (v : Vec (Ph K)) (n : ℕ) := ∑ j : Ph K, shift s j n * v j

theorem packet_norm (s : Bool) (v : Vec (Ph K)) :
    HasSum (fun n => packet s v n ^ 2) (mass v) := by
  have h (i j : Ph K) :=
    (shift_orth s (i:ℕ) (j:ℕ)).mul_right (v i * v j)
  have h₁ (i : Ph K) := hasSum_sum (s:=univ) (fun j _ => h i j)
  convert hasSum_sum (s:=univ) (fun i _ => h₁ i) using 1
  · funext n
    simp only [packet, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · simp [mass,Fin.val_inj,sq]

theorem packet_le (s : Bool) (v : Vec (Ph K)) (N : ℕ) :
    ∑ n ∈ range N, packet s v n ^ 2 ≤ mass v := by
  have h := packet_norm s v
  exact (h.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

theorem disp_bound (K : ℕ) (s : Bool) : Bnd (disp K s) 1 := by
  refine Bnd.of_sq zero_le_one fun v => ?_
  rw [one_pow,one_mul]
  change ∑ n : Ph K, (packet s v n)^2 ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun n => (packet s v n)^2)]
  exact packet_le ..

theorem pair_sum (j k : ℕ) :
    HasSum (fun n => shift true j n * shift false k n) (pairW j k) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded
    ((square_sum true j).summable.add (square_sum false k).summable) fun n => ?_
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (shift true j n - shift false k n),
    sq_nonneg (shift true j n + shift false k n)]

theorem bare_bound (K : ℕ) : Bnd (bare K) 1 := by
  refine Bnd.of_test zero_le_one fun u v => ?_
  have h (i j : Ph K) :=
    (pair_sum (j:ℕ) (i:ℕ)).mul_right (u i * v j)
  have h₁ (i : Ph K) := hasSum_sum (s:=univ) (fun j _ => h i j)
  have h₂ : HasSum (fun n => packet false u n * packet true v n)
      (u ⬝ᵥ (bare K *ᵥ v)) := by
    convert hasSum_sum (s:=univ) (fun i _ => h₁ i) using 1
    · funext n
      simp only [packet, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    · simp only [dotProduct, mulVec, bare, of_apply, Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
  rw [one_mul]
  refine le_of_tendsto h₂.tendsto_sum_nat.abs (Eventually.of_forall fun N => ?_)
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _) (len_nonneg _))
  rw [sq_abs, mul_pow, len_sq, len_sq]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul
    (packet_le _ _ _) (packet_le _ _ _) (sum_nonneg fun _ _ => sq_nonneg _) (mass_nonneg _))

end HH

/- Ion -/
open Finset Filter Topology
namespace HH

open Matrix

variable {K : ℕ}

@[simp] theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign]
@[simp] theorem sign_mul (s : Bool) : sign s * sign s = 1 := by rw [← sq,sign_sq]
@[simp] theorem sign_not (s : Bool) : sign (!s) = -sign s := by cases s <;> simp [sign]
@[simp] theorem sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> simp [sign]

theorem ionize_bound (K : ℕ) (s u : Bool) : Bnd (ionize K s u) 1 := by
  simpa [ionize] using (unitM_bound (true,u) (false,s)).tensor' (disp_bound K s)
theorem channel_bound (K : ℕ) (s u : Bool) : Bnd (channel K s u) 2 := by
  have a := ionize_bound K s u
  have b := ionize_bound K (!s) (!u)
  simpa [channel,one_add_one_eq_two] using
    ((a.tensor' b).smul (sign u)).add ((a.tensor' a.T).smul (sign s))

theorem hop_T (K : ℕ) : (hop K)ᵀ = hop K := by
  simp only [hop,transpose_sum,transpose_add,transpose_transpose]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun _ _ => add_comm ..

theorem hop_bound (K : ℕ) : Bnd (hop K) 16 := by
  have a (s u : Bool) := (channel_bound K s u).add (channel_bound K s u).T
  have b := Bnd.sum (s:=univ) (fun s _ => Bnd.sum (s:=univ) fun u _ => a s u)
  norm_num [hop] at b ⊢
  exact b
theorem pair_bound (K : ℕ) : Bnd (pairOp K) 1 := by
  simpa [pairOp] using (unitM_bound (false,false) (false,true)).tensor' (bare_bound K)

def ok {K : ℕ} (a : Ion K) : ℝ := if a.1.1 = false ∧ a.2 = 0 then 1 else 0
def par {K : ℕ} (a : Ion K) := sign a.1.1
theorem ok_vac (s : Bool) : ok (vac (K:=K) s) = 1 := by simp [ok,vac]
theorem ok_cases (a : Ion K) : ok a = 0 ∨ (ok a = 1 ∧ a = vac a.1.2) := by
  obtain ⟨⟨p,s⟩,n⟩ := a
  by_cases h : p = false ∧ n = 0
  · simp [h.1,h.2,ok,vac]
  · simp [ok,h]
theorem atom_nonneg (a : Ion K) : 0 ≤ atom a := by unfold atom; split <;> positivity
end HH
