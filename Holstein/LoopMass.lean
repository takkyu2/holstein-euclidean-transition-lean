module

public import Holstein.LoopLift

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

def bulk (q : Tile d L ℤ) : ℕ :=
  ∑ i, ∑ j, ∑ x, (q i j x).natAbs

omit [NeZero L] in
theorem small_tile (q : Tile d L ℤ) (i j : Fin d) (x : Sites d L) :
    (q i j x).natAbs ≤ bulk q := by
  refine (single_le_sum (f:=fun y => (q i j y).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans ?_
  refine (single_le_sum (f:=fun k => ∑ y, (q i k y).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ?_
  exact single_le_sum (f:=fun a => ∑ b, ∑ y, (q a b y).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

omit [NeZero L] in
theorem bulk_pos (w : q ≠ 0) : 0 < bulk q := by
  by_contra! t
  apply w;funext i j x
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((small_tile q i j x).trans t))

omit [NeZero L] in
theorem tile_cost (q : Tile d L ℤ) (i j) : costs (q i j) (bulk q) := by
  intro x
  have u : (((q i j x).natAbs:ℕ):ℝ) ≤ bulk q := Nat.cast_le.mpr (small_tile q i j x)
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at u
  exact u

theorem piece_cost (w : Closed q) (s : wraps z r q) (b : 2*r+1<L) (i : Fin d) :
    costs (piece z r q i) ((2*(r:ℝ)+2)^d*((2*r+1)*bulk q)) := by
  have h : Bill (upper z r) (2*r+1) q (bulk q) :=
    ⟨by omega,by positivity,w,(covers w s b).held,tile_cost _⟩
  have t := h.size (order d) i
  rw [order_length,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,
    show 2*(r:ℝ)+1+1 = 2*r+2 by ring] at t
  exact t

end Loop
end HH
