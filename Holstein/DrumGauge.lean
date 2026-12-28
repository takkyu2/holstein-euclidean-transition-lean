module

public import Holstein.DrumFlux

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
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {ω : Fin 2 → ℤ} {d m₀ : ℝ}

def Locked (S : Finset (Finset (Roads 2 L))) (x y : Sites 2 L) (h : Glow.Field 2 L → ℂ) :=
  ∀ A, Clean S A → points x y ⊆ A → ∀ F : Glow.Field 2 L, (∀ e ∈ A, F e = 0) →
    ∀ w, h (w+F) = h w

structure Localized (S : Finset (Finset (Roads 2 L))) (x y : Sites 2 L)
    (h : Glow.Field 2 L → ℂ) : Prop where
  cap : Cap h 1
  sym : Mirror h
  support : Locked S x y h
  free : (∀ A ∈ S, Disjoint A (points x y)) → h = fun _ => 1

def Family (S : Finset (Finset (Roads 2 L)))
    (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ) := ∀ x y, Localized S x y (H x y)

theorem Family.basic (q : Family S H) : Bundle S H :=
  fun x y => ⟨(q x y).cap,(q x y).sym,fun A w d F _ => (q x y).support A w d F,(q x y).free⟩

theorem spin_turn (n : ℤ) : spin (Arc.step n) = 1 := by
  rw [spin,Arc.step,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  ring

theorem spin_stays (b : 2*r < L) (e : seam L ω = F + grad f)
    (t : ∀ e ∈ box z r, F e = 0) (a : sep x z ≤ r) : spin (f x) = spin (f z) := by
  have p (y : Sites 2 L) (d : sep y z ≤ r) (i : Fin 2) :
      dist (spin (f y)) (spin (f (y+Period.shift i))) ≤ 0 := by
    have j : seam L ω (y,i) = (F+grad f) (y,i) := congrArg (fun G : Glow.Field 2 L => G (y,i)) e
    rw [seam,Loop.lift_val,PiLp.add_apply,t (y,i) (mem_filter.mpr ⟨mem_univ _,d⟩),
      zero_add,grad_eval] at j
    change Arc.step (Loop.seam L ω i y) = f y-f (y+Period.shift i) at j
    have k := (eq_sub_iff_add_eq.mp j).symm
    rw [k,spin_add,spin_turn,one_mul,dist_self]
  have h := oscillate (fun w => spin (f w)) (le_refl (0:ℝ)) p b a (y:=z) (by rw [sep_self];omega)
  rw [mul_zero] at h
  exact dist_le_zero.mp h

def reset (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ)
    (D : Glow.Field 2 L) (x y : Sites 2 L) (w : Glow.Field 2 L) :=
  signal (pitch 0 x y) (-D) * H x y w

@[simp] theorem reset_zero (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ) :
    reset H 0 = H := by
  funext x y F;simp [reset,signal]

theorem Bundle.reset_cap (q : Bundle S H) (D : Glow.Field 2 L) (n : ℕ) (x y : Sites 2 L) :
    Cap (batch (reset H D) n x y) 1 := by
  induction n generalizing x y with
  | zero =>
    refine Cap.twist (h:=reset H D x y) ⟨continuous_const.mul (q x y).cap.cont,fun w => ?_⟩ _
    rw [reset,norm_mul,signal,spin_norm,one_mul];exact (q x y).cap.le w
  | succ n ih => rw [batch];exact sample_cap fun _ => ih _ _

theorem batch_reset {c : ℂ}
    (a : ∀ v, sep v 0 ≤ 2*outer n → ∀ w,
      batch (reset H D) 0 (x+v) (y+v) (w+F) = c * batch H 0 (x+v) (y+v) w) (w) :
    batch (reset H D) n x y (w+F) = c * batch H n x y w := by
  induction n generalizing x y with
  | zero => simpa only [add_zero] using a 0 (by rw [sep_self];omega) w
  | succ n ih =>
    rw [batch,batch,sample,sample,mul_left_comm c]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ih ?_
    intro u v
    have t := Loop.triangle (i.val+u) i.val 0
    rw [offset] at t
    have e := Loop.in_cube.mp i.property
    have := outer_gap n
    simpa only [add_assoc] using a (i.val+u) (by omega)

end Drum
end HH
