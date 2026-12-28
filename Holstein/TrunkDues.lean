module

public import Holstein.TrunkCap
public import Holstein.TrunkSequence

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}

omit [NeZero L] in
theorem tax_edges (u : ℝ) (a : Token d L) (F : Glow.Field d L) :
    tax u a F = ∑ e : Roads d L, overhead u e.1 a * (F e)^2 := by
  rw [tax,Glow.part_sq,Token.zone,Glow.box,sum_filter,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp [overhead]

omit [NeZero L] in
theorem taxes_edges (u : ℝ) (l : List (Token d L)) (F : Glow.Field d L) :
    taxes u l F = ∑ e : Roads d L, (l.map (overhead u e.1)).sum * (F e)^2 := by
  induction l with
  | nil => simp [taxes]
  | cons a l ih =>
    simp only [taxes,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at ih ⊢
    rw [ih,tax_edges]

theorem Scheme.amount {u : ℝ} (s : Scheme b k q G X l Y)
    (j : d ≤ 3) (y : 0 ≤ u) (c : u ≤ unit b) (x : Sites d L) :
    (l.map (overhead u x)).sum ≤ Trunk.amount b (load q) (l.map Token.core) Y x := by
  rw [← mul_one (Trunk.amount ..),← pow_zero (1/2:ℝ)]
  refine sequence s.plan (amount_nn ..) (fun a w e => ?_) (fun _ _ _ => Nat.zero_le _)
  have t := s.parts _ w
  obtain ⟨r,_,z⟩ := (rank_ok b (load q) a.core).2
  have v : b ≤ a.n := by rw [t.grade];omega
  exact (price_le j y (c.trans (unit_ge v)) t.good.positive).trans
    (mul_le_mul_of_nonneg_right (s.cover w e) (by positivity))

theorem Scheme.limit {u : ℝ} (s : Scheme b k q G X l Y)
    (j : d ≤ 3) (y : 0 ≤ u) (c : u ≤ unit b) (F : Glow.Field d L) :
    taxes u l F ≤ ∑ e : Roads d L,
      Trunk.amount b (load q) (l.map Token.core) Y e.1 * (F e)^2 := by
  rw [taxes_edges]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (s.amount j y c _) (sq_nonneg _)

end Trunk
end HH
