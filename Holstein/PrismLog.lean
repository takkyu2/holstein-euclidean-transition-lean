module

public import Holstein.PrismCompose
public import Holstein.ArcLogChord
public import Holstein.LogRatio

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {E : Type} {F : (E → ℝ) → ℝ} {A : (E → ℂ) → ℂ}
    {x y : E → ℝ} {M δ h t η p : ℝ} {n : ℕ}
    {z : E → ℝ} (g : Mild δ F)

def bill (F : (E → ℝ) → ℝ) (x : E → ℝ) := -log (1 + F x)

include g

theorem Mild.lower (t : δ ≤ 1/2) (x : E → ℝ) : 1/2 ≤ 1+F x := by
  linarith only [t,(abs_le.mp (g.size x)).1]

theorem Mild.fee (t : δ ≤ 1/2) : Mild (12*δ) (bill F) := by
  constructor
  · intro x
    have w := Gas.Net.log_bottom (g.lower t x) (by norm_num : (1:ℝ)/2 ≤ 1)
    rw [log_one,sub_zero,add_sub_cancel_left] at w
    rw [bill,abs_neg]
    linarith only [w,g.size x,abs_nonneg (F x)]
  · intro x y h p a
    rw [bill,bill,neg_sub_neg,abs_sub_comm]
    have w := Gas.Net.log_bottom (g.lower t (x+y)) (g.lower t x)
    rw [add_sub_add_left_eq_sub] at w
    have u := g.lip x y h p a
    linarith only [w,u,abs_nonneg (F (x+y)-F x)]
  intro x y h p a
  have i := g.lip x y h p a
  have j := g.lip x (-y) h p (by simpa only [Pi.neg_apply,abs_neg] using a)
  rw [← sub_eq_add_neg] at j
  have u := Arc.log_chord (by norm_num : (0:ℝ) < 1/2) (g.lower t x) (g.lower t (x+y))
    (g.lower t (x-y)) (u:=δ*h) (z:=δ*h^2) (by rwa [add_sub_add_left_eq_sub])
    (by rwa [add_sub_add_left_eq_sub]) (by
      convert g.chord x y h p a using 2;ring)
  rw [show δ*h^2/(1/2)+2*((δ*h)^2/(1/2)^2) = 2*δ*h^2+8*(δ*h)^2 by ring] at u
  unfold bill
  have s := mul_nonneg ((abs_nonneg _).trans (g.size x)) (sub_nonneg.mpr t)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp u,mul_nonneg s (sq_nonneg h),
    mul_nonneg ((abs_nonneg _).trans (g.size x)) (sq_nonneg h)]

end Prism
end HH
