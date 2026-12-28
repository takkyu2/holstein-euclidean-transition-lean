module

public import Holstein.RailCarry

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk Globe
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

def fiber (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (D H J : Glow.Field d L) :=
  ∑' w : Fin d → ℤ, observe (drift k (H+Loop.lift (Loop.seam L w)) J U) O D

theorem seam_add (L : ℕ) [NeZero L] (z w : Fin d → ℤ) :
    Loop.seam L (z+w) = Loop.seam L z + Loop.seam L w := by
  funext i x
  simp only [Loop.seam,Pi.add_apply]
  split <;> simp

theorem fiber_shift (e : G ∈ silent O) (k : ℝ) (U : Glow.Field d L → ℝ)
    (D H J : Glow.Field d L) :
    fiber k U O D (H+G) J = fiber k U O D H J := by
  refine tsum_congr fun w => ?_
  rw [add_right_comm H G,observe_move e]

theorem fiber_seam (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (D H J : Glow.Field d L) (z : Fin d → ℤ) :
    fiber k U O D (H+Loop.lift (Loop.seam L z)) J = fiber k U O D H J := by
  unfold fiber
  conv_rhs => rw [← (Equiv.addLeft z).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [show (Equiv.addLeft z) w = z+w by rfl,seam_add,Loop.lift_add,add_assoc]

theorem Carries.fiber_eq (e : Carries O H q) (p : periodic O) (j : Loop.C u = q)
    (k : ℝ) (U : Glow.Field d L → ℝ) (D J : Glow.Field d L) :
    fiber k U O D H J = fiber k U O D (Loop.lift u) J := by
  obtain ⟨v,t,g⟩ := e
  obtain ⟨f,_,a⟩ := Loop.split (t.trans j.symm) 0
  have z := fiber_shift g k U D (Loop.lift v) J
  rw [show Loop.lift v + (H-Loop.lift v)=H by abel, a,Loop.lift_add,Loop.lift_add,fiber_shift (p f),fiber_seam] at z
  exact z

theorem fiber_wind (k : ℝ) (U : Glow.Field d L → ℝ) (D H J : Glow.Field d L) :
    fiber k U 1 D H J =
      ∑' w : Fin d → ℤ, observe (drift k (H+wind L w) J U) 1 D := by
  refine tsum_congr fun w => ?_
  obtain ⟨f,t⟩ := wind_seam L w
  rw [t,← add_assoc,observe_move (silent_one (F:=grad f) ⟨_,fun _ _ => rfl⟩)]

end Rail
end HH
