module

public import Holstein.TrunkCover

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}

def load (q : Loop.Tile d L ℤ) (x : Sites d L) := 1+Loop.loadAt q x

omit [NeZero L] in
theorem trim_mass (q : Loop.Tile d L ℤ) (A : Finset (Sites d L)) :
    mass (load q) A = A.card + Loop.bulk (Loop.trim q A) := by
  simp only [mass,load,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    Loop.bulk_sum,Loop.trim_at,← sum_filter,filter_mem_eq_inter,univ_inter]

omit [NeZero L] in
theorem load_size (w : Loop.marks q ⊆ X) :
    mass (load q) X = X.card + Loop.bulk q := by
  rw [trim_mass]
  have t : Loop.trim q X = q := by
    funext i j x
    by_cases h : x ∈ X
    · simp [Loop.trim,h]
    simp [Loop.trim,h,Loop.zero_off (mt (@w x) h)]
  rw [t]

omit [NeZero L] in
theorem trim_net (q : Loop.Tile d L ℤ) (A : Finset (Sites d L)) (i j : Fin d) :
    Loop.net (Loop.trim q A i j) = ∑ x ∈ A, q i j x := by
  simp [Loop.net,Loop.trim]

omit [NeZero L] in
theorem trim_wrap (a : z ∈ A) (h : diam A ≤ r) (q : Loop.Tile d L ℤ) :
    Loop.wraps z r (Loop.trim q A) := by
  intro i j x e
  exact ite_eq_right (fun w : x ∈ A => e.not_ge ((dist_le w a).trans h))

omit [NeZero L] in
theorem trim_minus (h : A ⊆ X) (q : Loop.Tile d L ℤ) :
    Loop.trim q (X \ A) = Loop.trim q X - Loop.trim q A := by
  funext i j x
  by_cases a : x ∈ A
  · simp [Loop.trim,a,h a]
  simp [Loop.trim,a]

end Trunk
end HH
