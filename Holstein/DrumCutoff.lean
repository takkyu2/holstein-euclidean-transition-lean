module

public import Holstein.DrumSquare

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

open Loop

theorem contained (b : 3 ≤ L) (p : ∀ x, r ≤ sep x z → f x = 0)
    {e : Roads 2 L} (t : e ∉ box z r) : grad f e = 0 := by
  obtain ⟨x,i⟩ := e
  have j : sep x z ≤ sep (x+Period.shift i) z + 1 := (sep_step b x z i).2
  have y : r < sep x z := lt_of_not_ge (fun u => t (mem_filter.mpr ⟨mem_univ _,u⟩))
  simp only [grad_eval,p x (by omega),p (x+Period.shift i) (by omega),sub_zero]

omit [NeZero L] in
theorem inside_sum (q : ∀ e ∉ A, F e = 0) :
    ‖F‖^2 = ∑ e ∈ A, F e ^ 2 := by
  rw [← part_sq]
  congr 2
  ext e
  by_cases s : e ∈ A
  · exact (val_on s).symm
  exact (q e s).trans (val_off s).symm

omit [NeZero L] in
theorem by_base (g : Sites 2 L → ℝ) (z : Sites 2 L) (r : ℕ) :
    ∑ e ∈ box z r, g e.1 = 2 * ∑ x ∈ cube z r, g x := by
  have e : box z r = cube z r ×ˢ univ := by ext x;simp [box,in_cube]
  rw [e,sum_product]
  simp [← mul_sum]

theorem cutoff (p : 1 ≤ r) (b : 16*r < L) (z : Sites 2 L)
    (t : F ∈ flat (box z (12*r))) :
    ∃ g : Sites 2 L → ℝ, (∀ x, 4*r ≤ sep x z → g x = 0) ∧
      (∀ e ∈ box z r, grad g e = F e) ∧
      ‖grad g‖ ≤ 512*‖limitTo (box z (12*r)) F‖ := by
  obtain ⟨f,u⟩ := t
  have l : 3 ≤ L := by omega
  obtain ⟨c,a⟩ := square f z (r:=4*r) (by omega)
  have i : limitTo (box z (3*(4*r))) (grad f) = limitTo (box z (12*r)) F := by
    rw [show 3*(4*r)=12*r by omega]
    ext e
    by_cases m : e ∈ box z (12*r)
    · rw [val_on m,val_on m,u e m]
    rw [val_off m,val_off m]
  rw [i,Nat.cast_mul,Nat.cast_ofNat] at a
  let g (y : Sites 2 L) := (Trunk.plateau z r y:ℝ) / r * (f y-c)
  have j (x) (b : 4*r ≤ sep x z) : g x = 0 := by
    simp [g,Trunk.plateau,Nat.sub_eq_zero_of_le b]
  have h : 0 < (r:ℝ) := by exact_mod_cast p
  have e (x) (t : sep x z ≤ 3*r) : g x = f x-c := by
    simp only [g,Trunk.plateau,min_eq_left (by omega : r ≤ 4*r-sep x z),div_self h.ne',one_mul]
  have d : box z (4*r) ⊆ box z (12*r) := Grove.box_up _ (by omega)
  refine ⟨g,j,?_,?_⟩
  · rintro ⟨x,k⟩ v
    have y : sep x z ≤ r := (mem_filter.mp v).2
    have w : sep (x+Period.shift k) z ≤ sep x z+1 := (sep_step l x z k).1
    rw [u _ (Grove.box_up _ (by omega) v)]
    simp only [grad_eval,e x (by omega),e (x+Period.shift k) (by omega),sub_sub_sub_cancel_right]
  apply le_of_sq_le_sq _ (by positivity)
  rw [inside_sum (A:=box z (4*r)) (fun _ v => contained l j v)]
  have q (e : Roads 2 L) (m : e ∈ box z (4*r)) :
      (grad g e)^2 ≤ 2*F e^2 + 2*((f e.1-c)/r)^2 := by
    rw [u e (d m)];exact cutoff_point l f z e.1 r p e.2 c
  refine (sum_le_sum q).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,by_base (fun x => ((f x-c)/r)^2)]
  simp only [div_pow,← sum_div]
  have v := (div_le_iff₀ (sq_pos_of_pos h)).mpr
    (show ∑ x ∈ cube z (4*r), (f x-c)^2 ≤
      (128:ℝ)^2*‖limitTo (box z (12*r)) F‖^2*r^2 from a.trans_eq (by ring))
  have w := sum_le_sum_of_subset_of_nonneg (f:=fun e => F e^2) d (fun _ _ _ => sq_nonneg _)
  rw [← part_sq (box z (12*r)) F] at w
  linarith only [v,w,sq_nonneg ‖limitTo (box z (12*r)) F‖]

end Drum
end HH
