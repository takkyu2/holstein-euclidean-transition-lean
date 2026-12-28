module

public import Holstein.DrumTransport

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

def anchor (n : ℕ) (x : Sites 2 L) := Loop.lower x (if n=0 then 0 else 8*outer n)

def readAt (n : ℕ) (x : Sites 2 L) := pool (outer n) (anchor n x)

def pitch (n : ℕ) (x y : Sites 2 L) : Glow.Field 2 L :=
  (flat univ).starProjection (Classical.choose (pool_flow (anchor n x) (anchor n y)
    (outer_one n)))

theorem pitch_mem (n : ℕ) (x y : Sites 2 L) : pitch n x y ∈ flat univ := inside ..

theorem pitch_eval (n : ℕ) (x y : Sites 2 L) (u : Sites 2 L → ℝ) :
    inner ℝ (pitch n x y) (grad u) = weigh (readAt n x) u-weigh (readAt n y) u := by
  let H := pool_flow (anchor n x) (anchor n y) (outer_one n)
  have t : grad u ∈ flat univ := ⟨_,fun _ _ => rfl⟩
  have e := ((flat univ).mem_orthogonal' _).mp (cut_orth _ (Classical.choose H)) _ t
  rw [cut,inner_sub_left] at e
  exact (sub_eq_zero.mp e).symm.trans (Classical.choose_spec H u)

theorem anchor_zero (x : Sites 2 L) : anchor 0 x = x := by
  funext i;simp [anchor,Loop.lower]

theorem pitch_zero (x y : Sites 2 L) (u : Sites 2 L → ℝ) :
    inner ℝ (pitch 0 x y) (grad u) = u x-u y := by
  rw [pitch_eval];simp [readAt,anchor_zero,outer,pool_one,weigh,Spread.point]

theorem anchor_near (x : Sites 2 L) (n : ℕ) : sep (anchor n x) x ≤ 8*outer n := by
  rw [Loop.reverse]
  apply front_near
  intro i
  simp only [anchor,Loop.lower,Loop.pos,sub_sub_cancel,Loop.cyclic_val]
  apply (Nat.mod_le ..).trans;split <;> omega

theorem anchor_far (x : Sites 2 L) (n : ℕ) (b : 16*outer (n+1) < L) :
    8*outer (n+1) ≤ sep (anchor (n+1) x) x := by
  rw [Loop.reverse]
  refine le_trans ?_ (Loop.dist_axis x (anchor (n+1) x) 0)
  simp only [anchor,Nat.succ_ne_zero,ite_false,Loop.lower,sub_sub_cancel,wrap,
    Loop.cyclic_val,Nat.mod_eq_of_lt (show 8*outer (n+1)<L by omega)]
  omega

theorem projected_norm (i : F ∈ flat univ)
    (e : ∀ u, |inner ℝ F (grad u)| ≤ t*‖grad u‖) (a : 0 ≤ t) : ‖F‖ ≤ t := by
  obtain ⟨g,v⟩ := i
  have w : grad g = F := by ext j;exact (v j (mem_univ _)).symm
  have h := e g
  rw [w,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  by_cases p : ‖F‖ = 0
  · exact p.trans_le a
  rw [sq] at h
  exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm p))

end Drum
end HH
