module

public import Holstein.ColorLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment


open Color
variable {c H x y r l : ℝ} {s : Cell.Spin} {h ℓ f : ℕ → ℝ} {ρ : Color → ℝ}
    {w : Text} {q : Visits}

def ratio (R : ℝ) (p : Point) := R⁻¹ * (p.1.2/2 + p.2.2/2)

theorem symbol_side (a b : Bool) (p : Point) : symbol (axis b a) p = (pick b p).2/2 := by
  cases a <;> simp [symbol,axis]

theorem split_ratio (ρ : Color → ℝ) (x y : ℝ) (s : Cell.Spin) (R : ℝ)
    (a : Bool) (n : ℕ) (w : Text) :
    R⁻¹ * (mix x y s ρ (fun p => ratio R p ^ n * mono (axis false a::w) p) +
      mix x y s ρ (fun p => ratio R p ^ n * mono (axis true a::w) p)) =
    mix x y s ρ (fun p => ratio R p ^ (n+1) * mono w p) := by
  have i (p : Point) : ratio R p ^ (n+1) * mono w p =
      R⁻¹ * (ratio R p ^ n * mono (axis false a::w) p + ratio R p ^ n * mono (axis true a::w) p) := by
    rw [pow_succ,mono_cons,mono_cons,symbol_side,symbol_side]
    simp only [pick,Bool.false_eq_true,↓reduceIte,ratio];ring
  simp only [mix,i];ring

theorem chrono_step (X : Type) [Fintype X] [DecidableEq X] (c h R : ℝ) (a : Bool) (n : ℕ)
    (w : Text) (q : Visits) :
    chrono c h (rotate X R a ^ (n+1) * eval X w) q =
    R⁻¹ * (chrono c h (rotate X R a ^ n * eval X (axis false a::w)) q +
      chrono c h (rotate X R a ^ n * eval X (axis true a::w)) q) := by
  rw [pow_succ,Matrix.mul_assoc,eval_cons,eval_cons]
  have e : rotate X R a * eval X w =
      R⁻¹ • (op X (axis false a) * eval X w + op X (axis true a) * eval X w) := by
    rw [rotate,smul_mul_assoc,add_mul]
  rw [e,mul_smul_comm,mul_add,chrono_smul,chrono_add]

theorem power_read (u : Law c f x y s ρ) (z : Legal q) (R : ℝ) (a : Bool) (n : ℕ) (w : Text)
    (d : (n:ℤ) * step a + Moment.total (w ++ bareList q) = 0) :
    Tendsto (fun m => chrono c (f m) (rotate (Fin m) R a ^ n * eval (Fin m) w) q)
      atTop (𝓝 (mix x y s ρ (fun p => ratio R p ^ n * mono (w ++ bareList q) p))) := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add] at d
    simpa only [pow_zero,one_mul] using plain u z w d
  | succ n ih =>
    have k (b : Bool) := ih (axis b a::w) (by
      rw [List.cons_append,total_cons,axis_grade]
      rw [Nat.cast_succ,add_mul,one_mul] at d
      omega)
    have h := ((k false).add (k true)).const_mul R⁻¹
    simp only [List.cons_append,split_ratio] at h
    simp only [chrono_step];exact h

end Phase
end HH
