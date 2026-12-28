module

public import Holstein.Border

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {B E : Finset (V × V)} {i j : V} {e e' : V × V}
open scoped Classical


variable {η B : ℝ}

structure LocalBound (B : ℝ) : Prop where
  nn : 0 ≤ B
  vertex : ∀ x, |M.site x| ≤ B
  pair : ∀ s t, M.cost s t ≤ B
  boundary : M.collar B

theorem body_bound (h : M.LocalBound B) (D : Finset V) (x : V → S) :
    |M.bodies D x| ≤ D.card * B := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h.vertex (shiftSite i x)).trans ?_)
  rw [sum_const,nsmul_eq_mul]

theorem expense_le (h : M.LocalBound B) (x : V → S) (E : Finset (V × V)) :
    ∑ e ∈ E, M.expense x e ≤ E.card * B := by
  refine (sum_le_sum fun i _ => h.pair (x i.1) (x (dst i))).trans ?_
  rw [sum_const,nsmul_eq_mul]

theorem erase_cost (h : M.LocalBound B) (c : M.dirs.card ≤ 3) {x y : V → S} (e : Same Aᶜ x y) :
    M.energy univ x ≤ M.energy univ y + 17*B*A.card := by
  have s := M.compare_inside h.boundary e
  rw [M.area_flip] at s
  have u : M.area A ≤ 6*A.card := by
    have v := (M.surface_size A).trans (Nat.mul_le_mul_left _ c)
    unfold area
    exact_mod_cast v.trans_eq (by ring : 2*A.card*3 = 6*A.card)
  have p : ((M.inner A).card:ℝ) ≤ 3*A.card := by
    have b : M.inner A ⊆ A ×ˢ M.dirs := by
      rw [M.outgoing]
      intro i t
      exact mem_filter.mpr ⟨(mem_filter.mp t).1,(mem_filter.mp t).2.1⟩
    have j := card_le_card b
    rw [card_product] at j
    exact_mod_cast j.trans ((Nat.mul_le_mul_left _ c).trans_eq (mul_comm _ 3))
  have f (E : Finset (V × V)) : 0 ≤ ∑ t ∈ E, M.expense x t :=
    sum_nonneg fun _ _ => M.nonneg ..
  have r := M.expense_le h y (M.leaves A)
  change _ ≤ M.area A * B at r
  have a := mul_le_mul_of_nonneg_right u h.nn
  have b := mul_le_mul_of_nonneg_right p h.nn
  rw [M.whole A,M.whole A]
  have k := abs_le.mp (M.body_bound h A x)
  have l := abs_le.mp (M.body_bound h A y)
  unfold energy at *
  linarith only [f (M.leaves A),f (M.inner A),r,s,k.2,l.1,a,b,M.expense_le h y (M.inner A)]

end Model

end Wall
end HH
