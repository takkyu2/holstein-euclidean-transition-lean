module

public import Holstein.TrunkInvoice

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

def overhead (u : ℝ) (x : Sites d L) (a : Token d L) : ℝ :=
  if sep x a.z ≤ outer a.n then 8*(Grove.cost d u a.n)^2 else 0

theorem at_most_one (i : sep x a.z ≤ outer a.n) (j : sep x c.z ≤ outer c.n)
    (h : Before a c) (p : c.Good k) : a.n < c.n := by
  have u := h.2 _ p.center
  have t := Loop.triangle a.z x c.z
  rw [Loop.reverse a.z x] at t
  exact h.1.lt_of_ne (by intro e;rw [← e] at j;omega)

theorem sequence {M u : ℝ} (h : Plan k Y l) (m : 0 ≤ M)
    (e : ∀ a ∈ l, sep x a.z ≤ outer a.n → 8*(Grove.cost d u a.n)^2 ≤ M*(1/2)^(a.n+1))
    (j : ∀ a ∈ l, sep x a.z ≤ outer a.n → r ≤ a.n) :
    (l.map (overhead u x)).sum ≤ M*(1/2)^r := by
  induction l generalizing r with
  | nil => simp;positivity
  | cons a l ih =>
    have t : Plan k Y l := h.tail
    have y (r : ℕ) := ih (r:=r) t (fun a g => e _ (List.mem_cons_of_mem _ g))
    rw [List.map_cons,List.sum_cons,overhead]
    split
    next g =>
      have v := y (r:=a.n+1) fun c i z => at_most_one g z
        ((List.pairwise_cons.mp h.order).1 _ i) (t.member _ i).1
      have w := e a List.mem_cons_self g
      have u := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (j _ List.mem_cons_self g)) m
      rw [pow_succ (1/2:ℝ) a.n] at v w
      linarith only [v,w,u]
    next =>
      rw [zero_add]
      exact y r fun a g => j _ (List.mem_cons_of_mem _ g)

end Trunk
end HH
