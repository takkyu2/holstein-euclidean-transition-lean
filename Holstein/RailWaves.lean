module

public import Holstein.RailCharge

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

def allWind (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (D : Glow.Field d L) (l : List (Token d L)) (H J : Glow.Field d L) :=
  ∑' w : Fin d → ℤ, stream k U O D l (H + Loop.lift (Loop.seam L w)) J

theorem all_nil (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (D H J : Glow.Field d L) : allWind k U O D [] H J = fiber k U O D H J := rfl

theorem all_cons (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (D : Glow.Field d L) (a : Token d L) (l : List (Token d L)) (H J : Glow.Field d L) :
    allWind k U O D (a::l) H J =
      ∑ b, allWind k U O D l (H+turn a.move b) (J+turn a.wet b) := by
  simp only [allWind,stream,Fintype.sum_bool,tsum_add,add_right_comm H (Loop.lift _)]

theorem stream_move (e : G ∈ silent O) (k : ℝ) (U : Glow.Field d L → ℝ)
    (D : Glow.Field d L) (l : List (Token d L)) (H J : Glow.Field d L) :
    stream k U O D l (H+G) J = stream k U O D l H J := by
  induction l generalizing H J with
  | nil => exact observe_move e _ _ _ _ _
  | cons a l ih =>
    rw [stream,stream]
    exact sum_congr rfl fun _ _ => by rw [add_right_comm H G,ih]

theorem all_main (k : ℝ) (U : Glow.Field d L → ℝ) (D : Glow.Field d L)
    (l : List (Token d L)) (H J : Glow.Field d L) :
    allWind k U 1 D l H J =
      ∑' w : Fin d → ℤ, stream k U 1 D l (H + wind L w) J := by
  refine tsum_congr fun w => ?_
  obtain ⟨f,t⟩ := wind_seam L w
  rw [t,← add_assoc,stream_move (silent_one (F:=grad f) ⟨_,fun _ _ => rfl⟩)]

end Rail
end HH
