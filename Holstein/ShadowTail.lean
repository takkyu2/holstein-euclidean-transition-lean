module

public import Holstein.ShadowVolume
public import Holstein.ShadowJoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}
open Web
variable {t r : Z8.Box d L} {z : Z8.Box d L → ℝ}

variable {X : Type} [Fintype X] {p : Dist X}

theorem rare_cover (u : M.dirs = axes d L) (b : d ≤ 3) (t : Z8.Box d L)
    {f : X → Z8.Box d L → ℝ} (s : Web.Sparse p (fun x => M.plates (f x)) fee) :
    p.prob (fun x => size (Z8.Box d L)/L * (1/2) ≤
      ∑ E ∈ M.plates (f x), M.portion t E) ≤ exp (-(size (Z8.Box d L)/L)/4) := by
  have v := M.shade_margin u b t
  have q : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have n := Web.region_cost fee_nn q v.reserve (M.portion t)
    (M.portion_le t) (M.portion_rate t)
  refine (Web.upper_tail s fee_nn (M.portion t) (M.portion_nn t) _).trans ?_
  rw [exp_le_exp]
  linarith only [n,div_pos (size_pos (Z8.Box d L)) q]

theorem shape_growth (m : 2 ≤ d) :
    (L:ℝ) ≤ size (Z8.Box d L)/L := by
  rw [le_div_iff₀ (show (0:ℝ) < L by exact_mod_cast NeZero.pos L),← sq]
  simp only [size,Z8.Box,Fintype.card_fun,Fintype.card_fin]
  exact_mod_cast Nat.pow_le_pow_right (NeZero.pos L) m

end Wall.Model
end HH
