module

public import Holstein.DeckPenalty

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove

theorem absorb {e j l z w : ℝ≥0∞} (h : e ≤ 1) (g : 6*l ≤ 1) (t : e ≤ j) :
    (1+e)*(2*z+6*(l*z+w)) ≤ 2*z+6*(l*z+(2*w+j*z)) := by
  calc
    _ = (2*z+6*(l*z)) + (2+6*l)*(e*z) + 6*((1+e)*w) := by ring
    _ ≤ (2*z+6*(l*z)) + 6*(j*z) + 6*(2*w) := by
      have x : 2+6*l ≤ 6 := (add_le_add_right g 2).trans (by norm_num)
      have y : 1+e ≤ 2 := (add_le_add_right h 1).trans_eq (by norm_num)
      gcongr
    _ = _ := by ring

theorem adjust {z t f g a u e j l w : ℝ≥0∞} (nz : a ≠ 0) (nt : a ≠ ⊤)
    (pay : a ≤ (1+e)*u) (h : e ≤ 1) (v : 6*l ≤ 1) (s : e ≤ j)
    (q : t*(f*u+g*u) ≤ 2*(z*a) + 6*(l*(z*a) + w*a)) :
    t*(f+g) ≤ 2*z+6*(l*z+(2*w+j*z)) := by
  apply (ENNReal.mul_le_mul_iff_right nz nt).mp
  calc
    _ ≤ (1+e)*u * (t*(f+g)) := by gcongr
    _ = (1+e)*(t*(f*u+g*u)) := by ring
    _ ≤ (1+e)*(2*(z*a) + 6*(l*(z*a) + w*a)) := by gcongr
    _ = a * ((1+e)*(2*z+6*(l*z+w))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb h v s) bot_le

end Deck
end HH
