module

public import Holstein.RailWeight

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

theorem stream_gap (k : ℝ) (U : Glow.Field d L → ℝ) (D : Glow.Field d L)
    (l : List (Token d L)) (H J F : Glow.Field d L) :
    stream k U (Wave.defect F) D l H J ≤ 2*stream k U 1 D l H J := by
  induction l generalizing H J with
  | nil =>
    simp only [stream,observe,Wave.test,Pi.one_apply,one_mul]
    refine le_trans ?_ (congrFun (over_scale _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)) D).le
    exact over_mono _ (fun x => mul_le_mul_of_nonneg_right (defect_le _ _) bot_le) _
  | cons a l ih =>
    rw [stream,stream,mul_sum]
    exact sum_le_sum fun _ _ => ih _ _

theorem all_gap (k : ℝ) (U : Glow.Field d L → ℝ) (D : Glow.Field d L)
    (l : List (Token d L)) (H J F : Glow.Field d L) :
    allWind k U (Wave.defect F) D l H J ≤ 2*allWind k U 1 D l H J := by
  rw [allWind,allWind,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (fun _ => stream_gap ..)

theorem corner_angle (k : ℝ) (U : Glow.Field d L → ℝ) (D : Glow.Field d L)
    (l : List (Token d L)) (F : Glow.Field d L) (w : Fin d → ℤ) :
    stream k U (Wave.defect F) D l (Loop.lift (Loop.seam L w)) 0 ≤
      2*costAt k U D l (wind L w) 0 := by
  refine (stream_gap ..).trans ?_
  obtain ⟨f,t⟩ := wind_seam L w
  rw [t,stream_move (silent_one (F:=grad f) ⟨_,fun _ _ => rfl⟩)]
  exact mul_le_mul_of_nonneg_left (cost_ge ..) bot_le

end Rail
end HH
