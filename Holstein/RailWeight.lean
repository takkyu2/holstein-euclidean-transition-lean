module

public import Holstein.RailCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

theorem isolate {α : Type} [Zero α] [DecidableEq α] (f : α → ℝ≥0∞) :
    ∑' i, f i = f 0 + ∑' i, if i=0 then 0 else f i := by
  rw [tsum_eq_add_tsum_ite 0]
  refine congrArg (f 0 + ·) (tsum_congr fun i => ?_)
  by_cases h : i=0 <;> simp [h]

def total (k : ℝ) (U : Glow.Field d L → ℝ)
    (D : Glow.Field d L) (l : List (Token d L)) (H J : Glow.Field d L) :=
  ∑' w : Fin d → ℤ, costAt k U D l (H+wind L w) J

theorem main_le (k : ℝ) (U : Glow.Field d L → ℝ)
    (D : Glow.Field d L) (l : List (Token d L)) (H J : Glow.Field d L) :
    stream k U 1 D l H J ≤ allWind k U 1 D l H J := by
  rw [all_main]
  have a := le_tsum (f:=fun w => stream k U 1 D l (H+wind L w) J) (0 : Fin d → ℤ)
  simpa using a

theorem wind_total (k : ℝ) (U : Glow.Field d L → ℝ)
    (D : Glow.Field d L) (l : List (Token d L)) (H J : Glow.Field d L) :
    allWind k U 1 D l H J ≤ total k U D l H J := by
  rw [all_main]
  exact tsum_le_tsum (fun _ => cost_ge ..)

theorem tail_sum (r : Ready b k δ U l Y) (p : Probe k D) :
    (∑' w : Fin d → ℤ, if w=0 then 0 else costAt k U D l (wind L w) 0) ≤
      pos (7-Trunk.rate b)*stream k U 1 0 l 0 0 := by
  have t := gaussian r.par.min r.par.max (0 : Glow.Field d L)
  simp only [zero_add] at t
  rw [sub_eq_add_neg,add_comm,pos_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t bot_le) bot_le)
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  split
  · exact bot_le
  next h =>
    rw [← mul_assoc,← pos_add,← sub_eq_add_neg]
    exact r.tail p h

theorem Ready.light (r : Ready b k δ U l Y) (p : Probe k D) :
    total k U D l 0 0 ≤ 3*stream k U 1 0 l 0 0 := by
  have h := r.drop D 0
  rw [wind_zero] at h
  have m := p.bound r.plan r.par.max r.seed.pos r.small
  have z : pos (taxes δ l D/2-Grove.gain k (D+0)) ≤ 2 :=
    (pos_mono (t:=1/2) (by linarith only [m,gain_nn r.par.toCool.pos.le (D+0)])).trans half_exp
  have a : pos (7-Trunk.rate b) ≤ 1 :=
    (pos_mono (by linarith only [rate_min b] : 7-Trunk.rate b ≤ 0)).trans_eq pos_zero
  simp only [total,zero_add]
  rw [isolate,wind_zero,
    show costAt k U D l 0 0 = stream k U 1 D l 0 0 by simp [costAt,factor]]
  refine (add_le_add (h.trans (mul_le_mul_of_nonneg_right z bot_le))
    ((tail_sum r p).trans (mul_le_mul_of_nonneg_right a bot_le))).trans_eq ?_
  rw [← add_mul];norm_num

end Rail
end HH
