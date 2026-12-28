module

public import Holstein.LoopMetric

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}

def cube (z : Sites d L) (r : ℕ) := univ.filter fun x => sep x z ≤ r

omit [NeZero L] in
theorem in_cube : x ∈ cube z r ↔ sep x z ≤ r := by simp [cube]

omit [NeZero L] in
theorem cube_mono (h : r ≤ R) : cube z r ⊆ cube z R :=
  fun _ p => in_cube.mpr ((in_cube.mp p).trans h)

theorem cube_card (z : Sites d L) (r : ℕ) : (cube z r).card ≤ (2*r+1)^d := by
  by_cases w : 2*r < L
  · let g (x : ↥(cube z r)) (i : Fin d) : Fin (2*r+1) :=
      ⟨pos (lower z r) i x, Nat.lt_succ_of_le (((start_ball w).mpr (in_cube.mp x.property)) i)⟩
    have e : Function.Injective g := by
      intro v u h
      apply Subtype.ext
      funext i
      have p := congrArg Fin.val (congrFun h i)
      exact sub_left_inj.mp (Fin.ext p :
        v.val i - lower z r i = u.val i - lower z r i)
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective g e
  apply (card_le_univ _).trans
  simp only [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _

theorem box_card (z : Sites d L) (r : ℕ) :
    (Glow.box z r).card ≤ (2*r+1)^d*d := by
  have h : Glow.box z r = cube z r ×ˢ univ := by ext x;simp [Glow.box,in_cube]
  rw [h,card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (cube_card _ _)

theorem join_cube (t : x ∈ cube y r) (q : y ∈ cube z R) : x ∈ cube z (r+R) :=
  in_cube.mpr ((triangle x y z).trans (Nat.add_le_add (in_cube.mp t) (in_cube.mp q)))

end Loop
end HH
