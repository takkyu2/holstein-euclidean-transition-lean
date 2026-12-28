module

public import Holstein.DrumPower

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

variable {T : Bool → E → ℝ} {O : Bool → E → ℂ} {h : E → ℂ} {D : E}

def amount (l : List E) (T : Bool → E → ℝ) (x : E) := ∑ b, normZ l (T b) x

def share (l : List E) (T : Bool → E → ℝ) (b : Bool) (x : E) :=
  normZ l (T b) x / amount l T x

def stir (l : List E) (T : Bool → E → ℝ) (O : Bool → E → ℂ) (x : E) :=
  ∑ b, (share l T b x:ℂ) * avg l (T b) (O b) x

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem amount_pos (l : List E) (T : Bool → E → ℝ) (x) : 0 < amount l T x :=
  sum_pos (fun _ _ => normZ_pos ..) univ_nonempty

theorem share_pos (l : List E) (T : Bool → E → ℝ) (b x) : 0 < share l T b x :=
  div_pos (normZ_pos ..) (amount_pos ..)

theorem shares (l : List E) (T : Bool → E → ℝ) (x) : ∑ b, share l T b x = 1 := by
  simp only [share,← sum_div]
  exact div_self (amount_pos ..).ne'

theorem share_slide (g : v ∈ space l) (T : Bool → E → ℝ) (b x) :
    share l T b (x+v) = share l T b x := by simp only [share,amount,normZ,slides _ g]

theorem share_same (l : List E) (T : Bool → E → ℝ)
    (e : ∀ b, reduce l (T b) y = t + reduce l (T b) x) (b : Bool) :
    share l T b y = share l T b x := by
  simp only [share,amount,normZ,e,neg_add,exp_add,← mul_sum]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

end

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem share_cont (p : ∀ b, Ready l (T b)) (b : Bool) : Continuous (share l T b) := by
  have a (b) : Continuous (normZ l (T b)) := (p b).red.neg.rexp
  exact (a b).div (continuous_finsetSum _ fun i _ => a i) fun _ => (amount_pos ..).ne'

theorem stir_cap (p : ∀ b, Ready l (T b)) (q : ∀ b, Cap (O b) 1) :
    Cap (stir l T O) 1 := by
  refine ⟨continuous_finsetSum _ (fun b _ => (Complex.continuous_ofReal.comp (share_cont p b)).mul
    ((q b).after (p b)).cont),fun x => ?_⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum fun b _ => ?_).trans_eq (shares l T x))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (share_pos ..).le]
  exact mul_le_of_le_one_right (share_pos ..).le ((q b).norm (p b) x)

theorem stir_slide (p : ∀ b, Ready l (T b)) (O : Bool → E → ℂ)
    (g : v ∈ space l) (x) : stir l T O (x+v) = stir l T O x := by
  simp only [stir,share_slide g,fun b => (p b).slip g (O b) x]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem stir_times (l : List E) (T : Bool → E → ℝ) (O : Bool → E → ℂ) (c : ℂ) :
    stir l T (fun b x => c * O b x) = fun x => c * stir l T O x := by
  funext x
  simp only [stir,avg,integral_const_mul,mul_sum,mul_left_comm c]

theorem stir_mirror (p : ∀ b, Ready l (T b)) (q : ∀ b, Continuous (O b))
    (t : Twin (T true) (T false)) (m : ∀ x, O true (-x) = conj (O false x)) :
    Mirror (stir l T O) := by
  have e (x) : O false (-x) = conj (O true x) := by
    have := m (-x);rw [neg_neg] at this;rw [this,starRingEnd_self_apply]
  intro x
  rw [stir,stir,Fintype.sum_bool,Fintype.sum_bool,
    avg_flip (p true) (p false) t (q true) (q false) m,
    avg_flip (p false) (p true) t.reverse (q false) (q true) e]
  simp only [share,amount,Fintype.sum_bool,normZ,t.reduce_of _ _,t.reverse.reduce_of _ _,
    map_add,map_mul,Complex.conj_ofReal]
  rw [add_comm (exp _),add_comm]

end Drum
end HH
