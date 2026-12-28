module

public import Holstein.RingDistance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


def nearEnd (x : Fin L) : Bool := decide (x.val ≤ L-x.val)

omit [NeZero L] in
theorem distinguish {x y : Fin L} (f : nearEnd x = nearEnd y)
    (g : wrap x = wrap y) : x = y := by
  apply Fin.ext
  unfold nearEnd at f
  unfold wrap at g
  by_cases a : x.val ≤ L-x.val
  · have b : y.val ≤ L-y.val := of_decide_eq_true (f ▸ decide_eq_true a)
    omega
  have b : ¬ y.val ≤ L-y.val := of_decide_eq_false (f ▸ decide_eq_false a)
  omega

def shell (x : Box 2 L) (r : ℕ) := univ.filter fun y => sep y x = r

omit [NeZero L] in
theorem span_two (x y : Box 2 L) : sep y x =
    max (wrap (y 0 - x 0)) (wrap (y 1 - x 1)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left ..
    exact le_max_right ..
  · exact le_sup (f:=fun i => wrap (y i - x i)) (mem_univ 0)
  exact le_sup (f:=fun i => wrap (y i - x i)) (mem_univ 1)

theorem shell_count (x : Box 2 L) (r : ℕ) : (shell x r).card ≤ 8*(r+1) := by
  let a (y : Box 2 L) := wrap (y 0-x 0)
  let b (y : Box 2 L) := wrap (y 1-x 1)
  let code (y : Box 2 L) := (nearEnd (y 0-x 0),nearEnd (y 1-x 1),
    decide (a y ≤ b y),min (a y) (b y))
  have q {y} (e : y ∈ shell x r) : max (a y) (b y) = r :=
    (span_two x y).symm.trans (mem_filter.mp e).2
  let D : Finset (Bool × Bool × Bool × ℕ) := univ ×ˢ (univ ×ˢ (univ ×ˢ range (r+1)))
  have p : (shell x r).card ≤ D.card := by
    apply card_le_card_of_injOn code
    · intro y h
      have t := q h
      change code y ∈ D
      simp only [code,D,mem_product,mem_univ,mem_range,true_and]
      omega
    intro y h z k e
    have w := q h
    have u := q k
    simp only [code,Prod.mk.injEq,decide_eq_decide] at e
    funext i
    fin_cases i
    · exact sub_left_inj.mp (distinguish e.1 (show a y = a z by omega))
    exact sub_left_inj.mp (distinguish e.2.1 (show b y = b z by omega))
  simp [D] at p
  omega

end Z8
end HH
