module

public import Holstein.DrumNest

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

open Spread Wave

theorem constant_on (b : 2*r < L) (h : ∀ e ∈ box z r, grad f e = 0)
    (a : sep x z ≤ r) : f x = f z := by
  have p := oscillate f (le_refl (0:ℝ)) (fun y d i => by
    have g := h (y,i) (mem_filter.mpr ⟨mem_univ _,d⟩)
    rw [grad_eval] at g
    rw [sub_eq_zero.mp g,dist_self]) b a (y:=z) (by rw [sep_self];omega)
  rw [mul_zero] at p
  exact dist_le_zero.mp p

theorem weigh_const (c : ℝ) (a : outer n ≤ L) (x : Sites 2 L) :
    weigh (readAt n x) (fun _ => c) = c := by
  have h := route_pay (diffuse (n:=1024*n) a (anchor n x)) (fun _ => c)
  rw [grad_const,norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h.symm.trans (by simp [weigh,Spread.point])

theorem read_on (b : 2*r < L) (h : ∀ e ∈ box z r, grad f e = 0)
    (a : sep x z + 9*outer n ≤ r) : weigh (readAt n x) f = f z := by
  refine Eq.trans ?_ (weigh_const (f z) (n:=n) (by omega) x)
  refine sum_congr rfl fun y _ => ?_
  by_cases t : y ∈ block (outer n) (anchor n x)
  · have u := block_near t
    have w := anchor_near x n
    have := Loop.triangle y (anchor n x) x
    have g := Loop.triangle y x z
    rw [constant_on b h (x:=y) (by omega)]
  simp [readAt,pool,t]

theorem pitch_on (b : 2*r < L) (h : ∀ e ∈ pairBox x y r, grad f e = 0)
    (a : sep v 0 + 9*outer n ≤ r) :
    inner ℝ (pitch n (x+v) (y+v)) (grad f) = f x-f y := by
  rw [pitch_eval,
    read_on b (fun e m => h e (mem_union_left _ m)) (by rwa [offset]),
    read_on b (fun e m => h e (mem_union_right _ m)) (by rwa [offset])]

theorem pitch_center (b : 2*r < L) (h : ∀ e ∈ pairBox x y r, grad f e = 0)
    (a : 9*outer n ≤ r) : inner ℝ (pitch n x y) (grad f) = f x-f y := by
  simpa only [add_zero] using pitch_on b h (v:=0) (n:=n) (by rw [sep_self,zero_add];exact a)

theorem pitch_diff (b : 2*r < L) (g : sep v 0 + 9*outer n ≤ r) (a : 9*outer m ≤ r)
    (x y : Sites 2 L) :
    Quiet (pairBox x y r) (signal (pitch n (x+v) (y+v) - pitch m x y)) := by
  rintro F ⟨f,p⟩ h G
  have e : F = grad f := by ext t;exact p _ (mem_univ t)
  subst F
  rw [signal_add]
  simp only [signal,inner_sub_left,pitch_on b h g,pitch_center b h a,sub_self,spin_zero,mul_one]

end Drum
end HH
