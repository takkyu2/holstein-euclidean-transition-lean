module

public import Holstein.TrunkDetach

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

def Bill (b : ℕ) (μ : Sites d L → ℕ) (p : List (Finset (Sites d L)))
    (Y : Finset (Sites d L)) (x : Sites d L) (A : Finset (Sites d L)) :=
  if Y = ∅ then A ∈ p ∧ near x (rank b μ A) A ∧ exposed b μ p A
  else A=Y

open scoped Classical in
def amount (b : ℕ) (μ : Sites d L → ℕ) (p : List (Finset (Sites d L)))
    (Y : Finset (Sites d L)) (x : Sites d L) :=
  ∑ A ∈ univ.filter (Bill b μ p Y x), unit (8192*rank b μ A)

omit [NeZero L] in
theorem amount_nn (b : ℕ) (μ : Sites d L → ℕ) (p : List (Finset (Sites d L)))
    (Y : Finset (Sites d L)) (x : Sites d L) : 0 ≤ amount b μ p Y x := by
  classical
  exact sum_nonneg fun _ _ => (unit_pos _).le

omit [NeZero L] in
theorem Bill.paid (i : Bill b μ p Y x A) :
    unit (8192*rank b μ A) ≤ amount b μ p Y x := by
  classical
  exact single_le_sum (f:=fun A => unit (8192*rank b μ A))
    (fun _ _ => (unit_pos _).le) (mem_filter.mpr ⟨mem_univ _,i⟩)

theorem Scheme.cover (s : Scheme b k q G X l Y) (i : a ∈ l)
    (e : sep x a.z ≤ outer a.n) :
    unit (8192*a.n) ≤ amount b (load q) (l.map Token.core) Y x := by
  by_cases v : Y = ∅
  · subst Y
    obtain ⟨A,y,h,t,m⟩ := s.select i e
    have p : Bill b (load q) (l.map Token.core) ∅ x A := by simp [Bill,y,h,t]
    exact (unit_ge (Nat.mul_le_mul_left _ m)).trans p.paid
  have p : Bill b (load q) (l.map Token.core) Y x Y := by simp [Bill,v]
  have t := s.big (nonempty_iff_ne_empty.mpr v)
  refine le_trans (unit_ge (Nat.mul_le_mul_left _ ?_)) p.paid
  by_contra! j
  have := outer_mono j.le
  have := (s.parts a i).good.small
  omega

end Trunk
end HH
