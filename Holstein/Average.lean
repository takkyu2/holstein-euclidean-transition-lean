module

public import Holstein.OrderGas

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall


variable {V S : Type} [AddCommGroup V] [Fintype V]

def average (f : (V → S) → V → ℝ) (z : V → S) :=
  (∑ i, f (shiftSite (-i) z) i) / size V

theorem translated (f : (V → S) → V → ℝ) (z : V → S) (D : Finset V) :
    ∑ i ∈ D, average f (shiftSite i z) =
      (∑ g, ∑ j ∈ shiftSet (-g) D, f (shiftSite g z) j) / size V := by
  simp only [average,← sum_div,Wall.Model.shift_shift,shiftSet,sum_map,
    Equiv.toEmbedding_apply,Equiv.coe_addLeft]
  congr 1
  rw [sum_comm (s:=univ) (t:=D)]
  refine sum_congr rfl fun i _ => ?_
  let h : Equiv.Perm V := ⟨fun j => i + -j,fun j => i + -j,fun j => by change i + -(i + -j)=j; abel,fun j => by change i + -(i + -j)=j; abel⟩
  exact Fintype.sum_equiv h _ _ fun j => by
    change _ = f (shiftSite (i + -j) z) (-(i + -j) + i)
    rw [show -(i + -j) + i = j by abel]

theorem reassemble (f : (V → S) → V → ℝ) (z : V → S) (v : ℝ)
    (h : ∀ g, ∑ j, f (shiftSite g z) j = v) :
    ∑ i, average f (shiftSite i z) = v := by
  have e (g : V) : shiftSet (-g) univ = univ := by ext;simp [mem_shift]
  rw [translated]
  simp only [e,h,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ v (size_pos V).ne'

end Gas
end HH
