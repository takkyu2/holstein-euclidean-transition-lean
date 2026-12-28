module

public import Holstein.SewJW

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d L m K : ℕ} [NeZero m] [NeZero L]


abbrev Sites (d L : ℕ) := Z8.Box d L
abbrev Roads (d L : ℕ) := Sites d L × Fin d

def shift (i : Fin d) : Sites d L := Z8.delta i true

def streets (d L : ℕ) [NeZero L] (e : Roads d L) : Sites d L × Sites d L :=
  (e.1,e.1+shift e.2)

variable {A : Type} [AddCommGroup A] [Module ℝ A]

theorem legs (h : 3 ≤ L) (x : Z8.Index d m L) (f : Z8.Index d m L → A) :
    ∑ y, Z8.wire d m L (x,y) • f y =
      (∑ k : Fin m, f (x.1,k)) + ∑ i, (f (x.1+shift i,x.2) + f (x.1-shift i,x.2)) := by
  have z (i : Fin d) : (Z8.delta i false : Sites d L) = -shift i := by
    simp [shift,Z8.delta,Pi.single_neg]
  simp only [Z8.wire,ite_smul,one_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter,
    Z8.graph_sum h,Fintype.sum_sum_type,Fintype.sum_prod_type (α₁:=Fin d),
    Fintype.sum_bool,Z8.offset,z]
  rcases x with ⟨v,j⟩
  congr 1
  · exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i => by simp
  exact sum_congr rfl fun i _ => by simp [sub_eq_add_neg,shift]

omit [Module ℝ A] [NeZero m] in
theorem turn (i : Fin d) (f : Z8.Index d m L → Z8.Index d m L → A) :
    (∑ v : Sites d L, ∑ j, f (v,j) (v-shift i,j)) =
      ∑ v : Sites d L, ∑ j, f (v+shift i,j) (v,j) := by
  symm
  exact Fintype.sum_equiv (Equiv.addRight (shift i)) _ _ fun v => by simp

end Period
end HH
