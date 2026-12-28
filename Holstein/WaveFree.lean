module

public import Holstein.WaveSandwich

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

def boltz {E : Type} (U : E → ℝ) := fun x => exp (-U x)
def Valid (U : ℝ → ℝ) := Density (boltz U)
def free (U : ℝ → ℝ) := -log (mass (boltz U))

theorem below (p : Valid f) (q : Valid g) (r : Valid h) {s : ℝ}
    (e : ∀ x y, s ≤ f x + g y - 2*h ((x+y)/2)) :
    s ≤ free f + free g - 2*free h := by
  have k (x y) : exp s * boltz f x * boltz g y ≤ boltz h ((x+y)/2) ^ 2 := by
    rw [boltz,boltz,boltz,sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith [e x y]
  have b := midpoint (Density.scale p (exp_pos s)) q r k
  rw [mass_scale] at b
  have t := Real.log_le_log (mul_pos (mul_pos (exp_pos _) (Density.size p)) (Density.size q)) b
  rw [log_mul (mul_pos (exp_pos _) (Density.size p)).ne' (Density.size q).ne',
    log_mul (exp_pos _).ne' (Density.size p).ne',log_exp,log_pow] at t
  norm_num at t
  unfold free;linarith only [t]

theorem above (p : Valid f) (q : Valid g) (r : Valid h) {s : ℝ}
    (e : ∀ x, f x + g x - 2*h x ≤ s) :
    free f + free g - 2*free h ≤ s := by
  have k (x) : boltz h x ^ 2 ≤ exp s * boltz f x * boltz g x := by
    rw [boltz,boltz,boltz,sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith [e x]
  have b := reverse_midpoint (Density.scale p (exp_pos s)) q r k
  rw [mass_scale] at b
  have t := Real.log_le_log (pow_pos (Density.size r) _) b
  rw [log_mul (mul_pos (exp_pos _) (Density.size p)).ne' (Density.size q).ne',
    log_mul (exp_pos _).ne' (Density.size p).ne',log_exp,log_pow] at t
  norm_num at t
  unfold free;linarith only [t]

end Wave
end HH
