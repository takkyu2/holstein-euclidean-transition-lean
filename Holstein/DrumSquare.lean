module

public import Holstein.DrumWalk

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

theorem square_point (f : Sites 2 L → ℝ) (p : x ∈ cube z r) :
    ∑ y ∈ cube z r, (f x - f y)^2 ≤
      ∑ v ∈ cube (0 : Sites 2 L) (2*r), (f x - f (x+v))^2 := by
  have h : (cube z r).image (fun y => y-x) ⊆ cube 0 (2*r) := by
    intro e i
    obtain ⟨y,a,rfl⟩ := mem_image.mp i
    rw [in_cube,from_origin]
    refine (triangle y z x).trans ?_
    rw [Loop.reverse z x,two_mul]
    exact Nat.add_le_add (in_cube.mp a) (in_cube.mp p)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _))
  rw [sum_image (by intro a _ b _ h;exact sub_left_inj.mp h)]
  simp

theorem square (f : Sites 2 L → ℝ) (z : Sites 2 L) (b : 4*r < L) :
    ∃ c : ℝ, ∑ x ∈ cube z r, (f x-c)^2 ≤
      (32*r*‖limitTo (box z (3*r)) (grad f)‖)^2 := by
  let T := ‖limitTo (box z (3*r)) (grad f)‖
  have h : ∑ y ∈ cube z r, ∑ x ∈ cube z r, (f x-f y)^2 ≤
      ∑ _y ∈ cube z r, (32*r*T)^2 := by
    rw [sum_comm]
    refine (sum_le_sum fun x p => square_point f p).trans ?_
    rw [sum_comm]
    refine (sum_le_sum fun v p => travel_bound f z b (in_cube.mp p)).trans ?_
    simp only [sum_const,nsmul_eq_mul,cube_size (show 2*(2*r)<L by omega),
      cube_size (show 2*r<L by omega),Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one,T]
    have h' : (2 * (2*(r:ℝ)) + 1)^2 ≤ 4*(2*r+1)^2 := by linarith only [Nat.cast_nonneg (α:=ℝ) r]
    exact (mul_le_mul_of_nonneg_right h' (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨y,_,w⟩ := exists_le_of_sum_le ⟨z,in_cube.mpr (by rw [sep_self];omega)⟩ h
  exact ⟨f y,w⟩

theorem cutoff_point (b : 3 ≤ L) (f : Sites 2 L → ℝ) (z x : Sites 2 L)
    (r : ℕ) (p : 1 ≤ r) (i : Fin 2) (c : ℝ) :
    (grad (fun y => (Trunk.plateau z r y:ℝ) / r * (f y-c)) (x,i))^2 ≤
      2*(grad f (x,i))^2 + 2*((f x - c)/r)^2 := by
  let y := x+Period.shift i
  let g (u : Sites 2 L) := (Trunk.plateau z r u:ℝ)
  have m : 0 < (r:ℝ) := by exact_mod_cast p
  have a : |g y/r| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) m.le),div_le_iff₀ m,one_mul]
    exact_mod_cast min_le_left _ _
  have h : |g x-g y| ≤ 1 := by
    have q := Trunk.gentle b z r i y
    unfold Trunk.slope at q
    rw [show y-Period.shift i = x by unfold y;abel,abs_sub_comm] at q
    exact q
  have e := pow_le_pow_left₀ (abs_nonneg _) a 2
  have j := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at e j
  have u := mul_le_mul_of_nonneg_right e (sq_nonneg (f x-f y))
  have v := mul_le_mul_of_nonneg_right j (sq_nonneg ((f x-c)/r))
  change (g x/r * (f x-c) - g y/r * (f y-c))^2 ≤ 2*(f x-f y)^2+_
  have d : g x/r*(f x-c) - g y/r*(f y-c) =
      g y/r*(f x-f y) + (g x-g y)*((f x-c)/r) := by ring
  rw [d]
  linarith only [u,v,sq_nonneg (g y/r*(f x-f y) - (g x-g y)*((f x-c)/r))]

end Drum
end HH
