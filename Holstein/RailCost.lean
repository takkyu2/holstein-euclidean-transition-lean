module

public import Holstein.RailTail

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

structure Params (d L b : ℕ) (k : ℝ) : Prop extends Cool b k where
  min : 2 ≤ d
  max : d ≤ 3
  side : 3 ≤ L

structure Ready (b : ℕ) (k δ : ℝ) (U : Glow.Field d L → ℝ)
    (l : List (Token d L)) (Y : Finset (Sites d L)) : Prop where
  par : Params d L b k
  plan : Plan k Y l
  seed : Seed (regions Y l) δ k U
  small : ∀ a ∈ l, δ ≤ unit a.n

def costAt (k : ℝ) (U : Glow.Field d L → ℝ)
    (D : Glow.Field d L) (l : List (Token d L)) (H J : Glow.Field d L) :=
  ENNReal.ofReal (factor k H J)*stream k U 1 D l H J

theorem cost_ge (k : ℝ) (U : Glow.Field d L → ℝ)
    (D : Glow.Field d L) (l : List (Token d L)) (H J : Glow.Field d L) :
    stream k U 1 D l H J ≤ costAt k U D l H J := by
  have e := ENNReal.ofReal_le_ofReal (factor_one k H J)
  rw [ENNReal.ofReal_one] at e
  unfold costAt
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right e bot_le)

theorem Ready.drop (r : Ready b k δ U l Y) (D : Glow.Field d L) (w : Fin d → ℤ) :
    stream k U 1 D l (wind L w) 0 ≤
      pos (taxes δ l D/2 - Grove.gain k (D+wind L w))*stream k U 1 0 l 0 0 := by
  have e : (0 : Glow.Field d L) ∈ spanOn (foot Y) := Submodule.zero_mem _
  have h := r.plan.erase (H:=wind L w) (t:=0) (U:=U) r.seed
    ((show 1 ≤ 2 by decide).trans r.par.min) r.par.max r.par.toCool.large
    e (fun x _ => wind_curl w x) (by simp) e D
  simpa [Wave.base,pos] using h

theorem Ready.tail (r : Ready b k δ U l Y) (p : Probe k D) (g : w ≠ 0) :
    costAt k U D l (wind L w) 0 ≤
      pos (-(Trunk.rate b)-‖wind L w‖^2)*stream k U 1 0 l 0 0 := by
  have t := p.bound r.plan r.par.max r.seed.pos r.small
  refine (mul_le_mul_of_nonneg_left (r.drop D w) bot_le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (tail_bound r.par.toCool p (wind_fixed L w) (wind_gap r.par.min L g) t) bot_le

end Rail
end HH
