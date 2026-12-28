module

public import Holstein.RailRemoval
public import Holstein.RailVision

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

variable (p : Scheme b k q G X l Y)
include p

theorem tail_list : detach l Y = l := by
  refine List.filter_eq_self.mpr fun a g => decide_eq_true ?_
  have t := (p.scan.output (List.mem_map_of_mem g)).2.2.2.2.2.2
  exact fun e => disjoint_left.mp t (p.parts a g).good.center (e ▸ (p.parts a g).good.center)

theorem core_rank (u : Y.Nonempty) (a : Token d L) (g : a ∈ l) :
    a.n ≤ Trunk.rank b (load q) Y := by
  have m := (p.parts _ g).good.small
  have t := p.big u
  by_contra! e
  have := outer_mono e.le
  omega

theorem ready (h : Params d L b k) (y : δ ≤ unit b) (e : Seed (regions Y l) δ k U) :
    Ready b k δ U l Y :=
  ⟨h,p.plan,e,fun _ t => y.trans (unit_ge (p.parts _ t).level)⟩

theorem terminal_fuel (h : Params d L b k) (y : δ ≤ unit b)
    (e : Seed (regions Y l) δ k U) (u : Y.Nonempty) (D : Glow.Field d L) :
    fuel δ l D ≤ ENNReal.ofReal (‖D‖^2) * pos (10000*Trunk.rank b (load q) Y) := by
  let n := Trunk.rank b (load q) Y
  have r := tax_bound p.plan h.max e.pos (ready p h y e).small (core_rank p u) D
  have a : 1 + unit (8192*n) ≤ exp (10000*n) := by
    have v := unit_one (8192*n)
    have w := rank_pos b (load q) Y
    have z : 8192*n+1 ≤ 10000*n := by unfold n;omega
    have f := (unit_ge z).trans (unit_exp _)
    rw [unit_next,Nat.cast_mul,Nat.cast_ofNat] at f
    linarith only [v,f]
  rw [fuel,pos,← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    unfold n at a
    linarith only [r,mul_le_mul_of_nonneg_left a (sq_nonneg ‖D‖)])

end Rail
end HH
