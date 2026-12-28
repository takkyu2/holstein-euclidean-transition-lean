module

public import Holstein.DrumStill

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

variable {δ C J K Z : Glow.Field 2 L} {I : Submodule ℝ (Glow.Field 2 L)} {u m₁ w₁ : ℝ}
theorem across_box {E : Type} {g : Sites 2 L → E} {c : E}
    (e : ∀ x, r < sep x z → ∀ i, g x = g (x+Period.shift i))
    (v : ∀ x, R ≤ sep x z → g x = c) (b : 2*R+1 < L)
    (h : r < sep x z) : g x = c := by
  have a : ∃ i, r < wrap (x i-z i) := by
    by_contra! q;exact h.not_ge (Finset.sup_le fun i _ => q i)
  obtain ⟨i,t⟩ := a
  obtain ⟨j,d⟩ := exists_ne i
  have m (n) : r < sep (Loop.atLine z j x n) z := by
    refine lt_of_lt_of_le ?_ (Loop.dist_axis _ _ i)
    simpa [Loop.atLine,d.symm] using t
  have u (n) : g (Loop.atLine z j x n) = g (Loop.atLine z j x 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Loop.atLine_next,← e _ (m n),ih]
  have y : R ≤ sep (Loop.atLine z j x R) z := by
    refine le_trans ?_ (Loop.dist_axis _ _ j)
    simp only [Loop.atLine,Function.update_self,add_sub_cancel_left,wrap,Loop.cyclic_val,
      Nat.mod_eq_of_lt (by omega : R < L)]
    omega
  exact (congrArg g (Loop.atLine_at z x j)).symm.trans
    ((u _).trans ((u R).symm.trans (v _ y)))

variable {u₀ : Loop.Chain 2 L ℤ}

theorem local_spin (a : α.Good k) (d : α.move = Loop.lift u₀ - grad f)
    (w : ∀ x, outer α.n ≤ sep x α.z → f x = 0)
    (t : innerR α.n < sep x α.z) : spin (f x) = 1 := by
  refine across_box (g:=fun v => spin (f v)) ?_ (fun _ q => by rw [w _ q,spin_zero]) a.small t
  intro y j i
  have e := a.held (y,i) (fun g => j.not_ge (mem_filter.mp g).2)
  rw [d,PiLp.sub_apply,sub_eq_zero,grad_eval] at e
  change Arc.step (u₀ i y) = f y - f (y+Period.shift i) at e
  rw [← eq_sub_iff_add_eq.mp e,spin_add,spin_turn,one_mul]

def NeutralAt (A : Finset (Roads 2 L)) (δ : Glow.Field 2 L) :=
  ∀ x y, Disjoint A (points x y) → signal (pitch 0 x y) δ = 1

theorem neutral_of (a : α.Good k) (d : α.move = Loop.lift u₀ - grad f)
    (w : ∀ x, outer α.n ≤ sep x α.z → f x = 0)
    (g : box α.z (innerR α.n) ⊆ A) : NeutralAt A (grad f) := by
  intro x y j
  have i (z : Sites 2 L) (t : (z,0) ∈ points x y) : spin (f z) = 1 :=
    local_spin a d w (lt_of_not_ge fun q =>
      disjoint_left.mp j (g (mem_filter.mpr ⟨mem_univ _,q⟩)) t)
  rw [signal,pitch_zero,spin_sub,i x (by simp [points]),i y (by simp [points]),map_one,mul_one]

end Drum
end HH
