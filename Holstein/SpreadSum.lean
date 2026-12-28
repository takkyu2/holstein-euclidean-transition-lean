module

public import Holstein.SpreadMove

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

theorem Move.scale (u : Move z r f g A) (b : ℝ) :
    Move z r (b • f) (b • g) (|b| * A) := by
  obtain ⟨F,h⟩ := u
  refine ⟨b • F,?_,fun x i t => ?_,fun x => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.bound (abs_nonneg _)
  · simp [h.outside x i t]
  have e : Glow.div (b • F) x = b * Glow.div F x := by
    simp only [Glow.div,PiLp.smul_apply,smul_eq_mul,mul_sum,mul_sub]
  simp [e,h.law,mul_sub]

variable {ι : Type} {U V : ι → Sites d L → ℝ} {b : ι → ℝ}

omit [NeZero L] in
theorem sum_val (s : Finset ι) (W : ι → Glow.Field d L) (e : Roads d L) :
    (∑ i ∈ s, W i) e = ∑ i ∈ s, W i e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [sum_insert h,sum_insert h,PiLp.add_apply,ih]

theorem many (s : Finset ι) (u : ∀ i ∈ s, Move z r (U i) (V i) (b i)) :
    Move z r (∑ i ∈ s, U i) (∑ i ∈ s, V i) (∑ i ∈ s, b i) := by
  classical
  unfold Move at u
  choose! W h using u
  refine ⟨∑ i ∈ s, W i,(norm_sum_le ..).trans (sum_le_sum fun i t => (h i t).bound),
    fun x j t => ?_,fun x => ?_⟩
  · rw [sum_val]
    exact sum_eq_zero fun i e => (h i e).outside _ _ t
  simp only [Glow.div,sum_val,Finset.sum_apply,← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i t => (h i t).law x

theorem mean [Fintype ι] [Nonempty ι] (u : ∀ i, Move z r f (V i) A) :
    Move z r f ((Fintype.card ι:ℝ)⁻¹ • ∑ i, V i) A := by
  have h := (many (U:=fun _ => f) (b:=fun _ => A) univ (fun i _ => u i)).scale
    (Fintype.card ι:ℝ)⁻¹
  rw [sum_const,sum_const,card_univ,abs_of_pos (by positivity),nsmul_eq_mul,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)] at h
  convert h using 1
  ext x;simp

end Spread
end HH
