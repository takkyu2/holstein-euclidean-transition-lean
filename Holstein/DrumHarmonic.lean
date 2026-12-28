module

public import Holstein.DrumCutoff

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

open Wave

def reach (r : ℕ) := 4^128*(12*r)+1

theorem deep (p : 1 ≤ r) (b : 4*reach r < L) (z : Sites 2 L)
    (g : ∀ y, sep y z ≤ reach r → Glow.div F y = 0)
    (c : ∀ y, sep y z ≤ reach r → ∀ i j, curl F y i j = 0) :
    ‖limitTo (box z (12*r)) F‖ ≤ ‖F‖/8192 := by
  unfold reach at b g c
  have a (i : Fin 2) : localSum (fun x => F (x,i)^2) z (12*r) ≤
      (1/8192^2)*∑ x, F (x,i)^2 := by
    have t := repeat_bound (d:=2) (y:=z) (by decide) (by decide) 128 b
      (by omega) (fun x => sq_nonneg (F (x,i)))
      (fun x u => subharmonic (fun y => F (y,i)) (harmonic g c (by omega) u.le i))
    have q (x : Sites 2 L) : mask (4^128*(12*r)) x z ≤ 1 := by unfold mask;split <;> norm_num
    refine t.trans (le_trans (mul_le_mul_of_nonneg_left (c:=∑ x, F (x,i)^2) ?_
      (by positivity : 0 ≤ ((5:ℝ)/6)^128)) ?_)
    · exact sum_le_sum fun x _ => mul_le_of_le_one_right (sq_nonneg _) (q x)
    exact mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  refine (box_norm (Subset.refl _) F).trans ?_
  rw [div_pow,field_norm]
  refine (sum_le_sum (s:=univ) fun i _ => a i).trans_eq ?_
  rw [← mul_sum];ring

theorem deep_piece (p : 1 ≤ r) (b : 4*reach r < L) (z : Sites 2 L)
    (t : F ∈ flat (box z (12*r))) (u : ∀ y, sep y z ≤ reach r → y ∈ j)
    (g : F ∈ (layer j)ᗮ) (c : ∀ y, sep y z ≤ reach r → ∀ i k, curl F y i k = 0) :
    ∃ G ∈ layer j, (∀ e ∈ box z r, G e = F e) ∧
      (∀ e ∉ box z (4*r), G e = 0) ∧ ‖G‖ ≤ ‖F‖/16 := by
  have a : 16*r < L := by unfold reach at b;omega
  obtain ⟨f,q,h,w⟩ := cutoff p a z t
  have d := deep (F:=F) p b z (fun y i => by
    rw [← Glow.star]
    exact ((layer j).mem_orthogonal' _).mp g _ (pole_in (u y i))) c
  have i : grad f ∈ layer j := by
    apply layer_in
    exact fun x m => q x (by have := mt (u x) m;unfold reach at this;omega)
  exact ⟨grad f,i,h,fun _ v => contained (by omega) q v,by linarith only [w,d]⟩

end Drum
end HH
