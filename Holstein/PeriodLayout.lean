module

public import Holstein.PeriodWire

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d L m K : ℕ} [NeZero m] [NeZero L]


theorem entire {A : Type} [AddCommGroup A] [Module ℝ A] (h : 3 ≤ L)
    (f : Z8.Index d m L → Z8.Index d m L → A) :
    (∑ e : Edge (Z8.Index d m L), Z8.wire d m L e • f e.1 e.2) =
      (∑ v : Sites d L, ∑ e : Edge (Fin m), f (v,e.1) (v,e.2)) +
      ∑ i : Roads d L, ∑ j, (f ((streets d L i).1,j) ((streets d L i).2,j) +
                               f ((streets d L i).2,j) ((streets d L i).1,j)) := by
  rw [Fintype.sum_prod_type]
  simp only [legs h,Fintype.sum_prod_type (α₁:=Sites d L),
    Fintype.sum_prod_type (α₁:=Fin m),sum_add_distrib,streets]
  congr 1
  simp_rw [show ∀ v : Sites d L,
      (∑ j, ∑ i, f (v,j) (v+shift i,j)) = ∑ i, ∑ j, f (v,j) (v+shift i,j)
      from fun _ => sum_comm,
    show ∀ v : Sites d L,
      (∑ j, ∑ i, f (v,j) (v-shift i,j)) = ∑ i, ∑ j, f (v,j) (v-shift i,j)
      from fun _ => sum_comm]
  congr 1
  rw [sum_comm]
  simp_rw [turn _ f]
  exact sum_comm

def arrange (d m L : ℕ) : Atom (Sites d L) m ≃ Site (Z8.Index d m L) where
  toFun s := (s.2.1,s.1,s.2.2)
  invFun s := (s.2.1,s.1,s.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def physical (d m L : ℕ) :=
  (standard (Z8.Index d m L)).pull (arrange d m L).toEmbedding

end Period
end HH
