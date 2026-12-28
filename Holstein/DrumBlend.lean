module

public import Holstein.DrumCloud

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}

variable {ι : Type} [Fintype ι] [Nonempty ι] {h u : ι → ℝ}

def mix (h : ι → ℝ) := (Fintype.card ι:ℝ)⁻¹ * ∑ i, h i

omit [Nonempty ι] in
theorem mix_mono (q : ∀ i, h i ≤ u i) : mix h ≤ mix u :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => q i)) (by positivity)

theorem mix_fix (u : ℝ) : mix (fun _ : ι => u) = u := by
  rw [mix,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem mix_le (q : ∀ i, h i ≤ t) : mix h ≤ t :=
  (mix_mono q).trans_eq (mix_fix _)

theorem le_mix (q : ∀ i, t ≤ h i) : t ≤ mix h :=
  (mix_fix (ι:=ι) t).symm.trans_le (mix_mono q)

omit [Nonempty ι] in
theorem mix_add (h u : ι → ℝ) : mix (fun i => h i + u i) = mix h + mix u := by
  rw [mix,sum_add_distrib,mul_add];rfl

omit [Nonempty ι] in
theorem mix_mul (t : ℝ) (h : ι → ℝ) : mix (fun i => t * h i) = t * mix h := by
  rw [mix,← mul_sum,mul_left_comm];rfl

omit [Nonempty ι] in
theorem interchange {κ : Type} [Fintype κ] (h : ι → κ → ℝ) :
    mix (fun i => mix (h i)) = mix (fun j => mix (fun i => h i j)) := by
  simp only [mix,← mul_sum]
  rw [sum_comm,mul_left_comm]

def window (n : ℕ) (f : Sites 2 L → ℝ) (z : Sites 2 L) :=
  mix (fun v : Shifts L n => f (z+v.val))

def roll : ℕ → (Sites 2 L → ℝ) → Sites 2 L → ℝ
  | 0,f => f
  | n+1,f => window (n+1) (roll n f)

theorem window_comm (n m : ℕ) (f : Sites 2 L → ℝ) :
    window n (window m f) = window m (window n f) := by
  funext z
  unfold window
  rw [interchange (fun (v : Shifts L n) (w : Shifts L m) => f (z+v.val+w.val))]
  exact congrArg mix (funext fun w => congrArg mix (funext fun v => congrArg f (add_right_comm z v.val w.val)))

theorem roll_comm (n m : ℕ) (f : Sites 2 L → ℝ) :
    window n (roll m f) = roll m (window n f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [roll,roll,window_comm,ih]

theorem roll_le (n : ℕ) (q : ∀ y, f y ≤ t) (x) : roll n f x ≤ t := by
  induction n generalizing x with
  | zero => exact q _
  | succ n ih => rw [roll];exact mix_le fun _ => ih _

theorem roll_nn (n : ℕ) (q : ∀ y, 0 ≤ f y) (x) : 0 ≤ roll n f x := by
  induction n generalizing x with
  | zero => exact q _
  | succ n ih => rw [roll];exact le_mix fun _ => ih _

theorem roll_on (n : ℕ) (q : ∀ w, sep w x ≤ 2*outer n → f w = t) : roll n f x = t := by
  induction n generalizing x with
  | zero => exact q _ (by rw [sep_self];omega)
  | succ n ih =>
    have i (v : Shifts L (n+1)) : roll n f (x+v.val) = t := by
      refine ih fun w h => q w ((Loop.triangle w (x+v.val) x).trans ?_)
      have := outer_gap n
      have := moved x v
      omega
    simp only [roll,window,i,mix_fix]

theorem window_total (n : ℕ) (f : Sites 2 L → ℝ) : mix (window n f) = mix f := by
  unfold window
  rw [interchange (fun (x : Sites 2 L) (v : Shifts L n) => f (x+v.val))]
  have h (u : Sites 2 L) : mix (fun x => f (x+u)) = mix f := by
    rw [mix,Fintype.sum_equiv (Equiv.addRight u) (fun x => f (x+u)) f (fun _ => rfl)]
    rfl
  simp only [h,mix_fix]

theorem roll_mono (n : ℕ) (q : ∀ y, f y ≤ g y) (x) : roll n f x ≤ roll n g x := by
  induction n generalizing x with
  | zero => exact q _
  | succ n ih =>
    rw [roll,roll];exact mix_mono fun _ => ih _

theorem roll_add (n : ℕ) (f g : Sites 2 L → ℝ) (x) :
    roll n (fun z => f z + g z) x = roll n f x + roll n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [roll,window,ih,mix_add]

theorem roll_total (n : ℕ) (f : Sites 2 L → ℝ) : mix (roll n f) = mix f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [roll,window_total,ih]

end Drum
end HH
