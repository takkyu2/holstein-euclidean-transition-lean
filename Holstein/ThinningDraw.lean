module

public import Holstein.ThinningSparse

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : Net V} {w : Finset V → ℝ} {p : ℝ} {A B C D : Finset V} {i j : V}

def draw (hp : 0 < p) (hl : p ≤ 1/2) (h : G.Light w) (g : G.Light (inflate p w)) :
    Wall.Dist (Finset V) where
  w A := ticket p w A / partition w univ
  nn A := div_nonneg (ticket_nn hp (by linarith) g A) (G.healthy h _).1.le
  total := by rw [← sum_div,sum_ticket hp,div_self (G.healthy h _).1.ne']

theorem draw_sparse (hp : 0 < p) (hl : p ≤ 1/2) (h : G.Light w)
    (g : G.Light (inflate p w)) (B : Finset V) :
    (draw hp hl h g).prob (fun A => B ⊆ A) ≤ (3*p)^B.card := by
  let q := draw hp hl h g
  have f : q.prob (fun A => B ⊆ A) = ∑ A with B ⊆ A, q.w A := by
    rw [Dist.prob_formula,sum_filter]
    exact sum_congr rfl fun A _ => by split_ifs <;> rfl
  rw [f]
  refine le_trans (b:=(3*p)^B.card * ∑ A, q.w A) ?_ (by rw [q.total,mul_one])
  rw [mul_sum]
  refine sum_le_sum_of_injOn (· \ B) ?_ (subset_univ _) ?_ (fun A _ _ =>
    mul_nonneg (by positivity) (q.nn A))
  · intro D v E u a
    exact (sdiff_union_of_subset (mem_filter.mp v).2).symm.trans
      ((congrArg (· ∪ B) a).trans (sdiff_union_of_subset (mem_filter.mp u).2))
  · intro A u
    dsimp only [draw,q]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (drop_subset hp hl g (mem_filter.mp u).2)
      (G.healthy h _).1.le

end Gas.Net
end HH
