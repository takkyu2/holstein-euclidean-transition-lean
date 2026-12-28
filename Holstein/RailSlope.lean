module

public import Holstein.RailCost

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

omit [NeZero L] in
theorem taxes_nn (δ : ℝ) (l : List (Token d L)) (D : Glow.Field d L) : 0 ≤ taxes δ l D := by
  rw [taxes_edges]
  refine sum_nonneg fun e _ => mul_nonneg ?_ (sq_nonneg _)
  refine List.sum_nonneg fun a i => ?_
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
  unfold overhead
  split <;> positivity

omit [NeZero L] in
theorem rebate_le (g : 1 ≤ k) (H J D : Glow.Field d L) (e : 0 ≤ t) :
    rebate k J H D t ≤ (‖D‖^2+t)*factor k H J := by
  have a := mul_nonneg (mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr g))
    (mul_nonneg (add_nonneg (sq_nonneg ‖H‖) (sq_nonneg ‖J‖)) e)
  have u := mul_nonneg (sq_nonneg k)
    (mul_nonneg (add_nonneg (sq_nonneg ‖H‖) (sq_nonneg ‖J‖)) e)
  have v := mul_nonneg (sq_nonneg k)
    (mul_nonneg (add_nonneg (sq_nonneg ‖H‖) (sq_nonneg ‖J‖)) (sq_nonneg ‖D‖))
  unfold rebate factor
  linarith only [a,u,v,e,sq_nonneg ‖D‖]

theorem Ready.finite (r : Ready b k δ U l Y) (e : J ∈ spanOn (foot Y)) (D H : Glow.Field d L) :
    stream k U 1 D l H J ≠ ⊤ := by
  obtain ⟨_,_,_,f⟩ := r.plan.evaluate r.seed (by have := r.par.min;omega)
    r.par.max r.par.toCool.large
  rw [f.forced e,flux]
  exact ENNReal.ofReal_ne_top

def tilt (k : ℝ) (D : Glow.Field d L) := ENNReal.ofReal (1+Grove.gain k D)

def fuel (δ : ℝ) (l : List (Token d L)) (D : Glow.Field d L) :=
  ENNReal.ofReal (‖D‖^2 + taxes δ l D)

end Rail
end HH
