module

public import Holstein.TrunkPaid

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
variable {H J v : Glow.Field d L} {s t : ℝ}

def Probe (k : ℝ) (v : Glow.Field d L) : Prop :=
  k*‖v‖^2 ≤ 1 ∧ unit (8192*L)*‖v‖^2 ≤ 1

omit [NeZero L] in
theorem Probe.neg (p : Probe k v) : Probe k (-v) := by simpa [Probe] using p

theorem Matches.level (h : Matches b k q G a) : b ≤ a.n := by
  obtain ⟨_,_,v⟩ := (rank_ok b (load q) a.core).2
  rw [h.grade]
  omega

theorem overhead_le {u : ℝ} (g : Plan k Y l) (j : d ≤ 3) (t : 0 ≤ u)
    (c : ∀ a ∈ l, u ≤ unit a.n) (w : ∀ a ∈ l, a.n ≤ n) (x : Sites d L) :
    (l.map (overhead u x)).sum ≤ unit (8192*n) := by
  refine le_trans (sequence (M:=unit (8192*n)) (r:=0) g (unit_pos _).le
    ?_ (fun _ _ _ => Nat.zero_le _)) (by simp)
  intro a i _
  exact (price_le j t (c _ i) (g.member _ i).1.positive).trans
    (mul_le_mul_of_nonneg_right (unit_ge (Nat.mul_le_mul_left _ (w _ i))) (by positivity))

theorem tax_bound {u : ℝ} (g : Plan k Y l) (j : d ≤ 3) (t : 0 ≤ u)
    (c : ∀ a ∈ l, u ≤ unit a.n) (w : ∀ a ∈ l, a.n ≤ n) (v : Glow.Field d L) :
    taxes u l v ≤ unit (8192*n)*‖v‖^2 := by
  simp only [taxes_edges,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,mul_sum]
  exact sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (overhead_le g j t c w _) (sq_nonneg _)

theorem Probe.bound {u : ℝ} (r : Probe k v) (g : Plan k Y l) (j : d ≤ 3) (t : 0 ≤ u)
    (c : ∀ a ∈ l, u ≤ unit a.n) : taxes u l v ≤ 1 := by
  refine (tax_bound g j t c ?_ v).trans r.2
  intro a i
  have u := (g.member _ i).1.small
  have q : 2^a.n ≤ outer a.n := Nat.pow_le_pow_right (by decide) (by omega)
  have h := Nat.lt_two_pow_self (n:=a.n)
  omega

end Trunk
end HH
