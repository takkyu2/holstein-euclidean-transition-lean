module

public import Holstein.DrumSwitch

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
theorem off_share (a : Patch A l F G U) (e : ∀ b, Ready (poles l) (offer k F G U b))
    (d : C ∈ spanOn Aᶜ) (b : Bool) (x) :
    share (poles l) (offer k F G U) b (x+C) = share (poles l) (offer k F G U) b x := by
  refine share_same _ _ (t:=U (x+C)-U x) (fun i => ?_) b
  refine reduce_delta (e i).good (e i).good fun y t => ?_
  have j := a.sep x C d y (a.sub t)
  have w := a.sep.near k (turn_mem a.f i) (turn_mem a.g i) (x+y) C d
  rw [add_right_comm x y C] at w
  unfold offer
  unfold rect at j
  linarith only [j,w]

theorem off_fuse (a : Patch A l F G U) (e : ∀ b, Ready (poles l) (offer k F G U b))
    (q : Cap h 1) (d : C ∈ spanOn Aᶜ) (g : ∀ x, h (x+C) = h x) (δ D x) :
    fuse l k F G δ D U h (x+C) = fuse l k F G δ D U h x := by
  let T := offer k F G U
  let O := signed D 0 F δ h
  have v (b : Bool) :
      avg (poles l) (T b) (O b) (x+C) = signal D C * avg (poles l) (T b) (O b) x := by
    have c := (q.signed D 0 F δ b).cont
    rw [add_comm]
    refine shift_avg (off_iff.mp d) (a.sep.move k _ _) a.sub (e b) c c (fun w => ?_) x
    simp only [signed,phased,add_right_comm w C (Globe.turn F b),g,add_sub_right_comm w C,
      signal_add]
    ring
  have i : stir (poles l) T O (x+C) = signal D C * stir (poles l) T O x := by
    rw [stir,stir,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [v,off_share a e d,mul_left_comm]
  change signal D (-(x+C))*stir (poles l) T O (x+C) = signal D (-x)*stir (poles l) T O x
  rw [i,← mul_assoc,← signal_add,show -(x+C)+C = -x by abel]

theorem off_pole (m : 3 ≤ L) (t : layer l ≤ spanOn A) (d : (x,0) ∉ A) :
    x ∉ l := by
  intro b
  have j := t (pole_in b) (x,0) d
  have i : x+Period.shift 0 ≠ x := fun u => delta_ne m (0:Fin 2) true (add_left_cancel (u.trans (add_zero x).symm))
  simp [Glow.pole,grad_eval,i] at j

theorem off_frequency (m : 3 ≤ L) (t : layer l ≤ spanOn A)
    (d : Disjoint A (points x y)) (z : Glow.Field 2 L) (u : z ∈ layer l) :
    signal (pitch 0 x y) z = 1 := by
  obtain ⟨f,rfl,g⟩ := layer_mem u
  have a : (x,0) ∉ A := fun b => disjoint_left.mp d b (by simp [points])
  have b : (y,0) ∉ A := fun b => disjoint_left.mp d b (by simp [points])
  rw [signal,pitch_zero,g x (off_pole m t a),g y (off_pole m t b),sub_zero,spin_zero]

omit [NeZero L] in
theorem clean_other (a : Clean S A) : Clean S Aᶜ := by
  intro B t
  rcases a _ t with r|r
  · exact Or.inr (disjoint_left.mpr fun _ h g => mem_compl.mp g (r h))
  exact Or.inl (fun _ h => mem_compl.mpr (disjoint_left.mp r h))

end Drum
end HH
