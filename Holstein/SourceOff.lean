module

public import Holstein.SourceCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical
variable {w : Finset V → ℝ} {z : Finset V → ℂ} {K : ℝ}


theorem totalC_le (h : G.Light w) (g : G.distributed z) (p : 0 ≤ K)
    (b : ∀ C, ‖z C‖ ≤ K * dilute^C.card) (U : Finset V)
    (s : ∀ C ⊆ A, Disjoint C U → z C = (w C : ℂ)) :
    ‖totalC z A‖ ≤ (2*(1+K))^U.card * partition w A := by
  induction U using Finset.induction_on generalizing A with
  | empty =>
    have d : totalC z A = (partition w A : ℂ) := by
      simp only [totalC,partition,Complex.ofReal_sum]
      exact sum_congr rfl fun C u => s C (mem_powerset.mp u) (by simp)
    rw [d,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (G.healthy h A).1,card_empty,
      pow_zero,one_mul]
  | @insert i U v ih =>
    rw [card_insert_of_notMem v,pow_succ']
    refine G.cost_step h g p b (i:=i) ?_ (by positivity)
    intro Y a
    refine ih fun C c l => s C ((c.trans a).trans (erase_subset ..)) ?_
    exact disjoint_insert_right.mpr ⟨fun r => (mem_erase.mp (a (c r))).1 rfl,l⟩

end Gas.Net
end HH
