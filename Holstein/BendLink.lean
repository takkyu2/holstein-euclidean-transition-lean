module

public import Holstein.BendPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W)
variable (p : G → V) (r : G → W) (u : G → ℂ) (z : V → Sew.Tag) (w : W → Sew.Tag)


theorem cross_arrow (a : Layout (V × X)) (b : Layout (W × X)) (x : V × X) (y : W × X)
    (d γ : Bool) : rel (cut V W X (Ion K)) (arrow K (both a b) (L W x) (R V y) d γ) =
      tensor (arm K a true x d γ) (arm K b false y d γ) := by
  have h : (Join.P (V × X) K)ᵀ = Join.P (V × X) K := diagonal_transpose _
  cases d <;> simp only [arrow,ite_true,Bool.false_eq_true,ite_false,rel_mul,rel_T,mode_L,
    mode_R,ten_T,transpose_one,h,ten_mul,Matrix.one_mul,Matrix.mul_one,
    arm_in,arm_out,base_arm,adj_arm]

def signal (j : Leads G S.m) := pulse (u j.1) j.2.2.2.1

def extra (u : G → ℂ) : (E ⊕ F) ⊕ G → ℂ := Sum.elim 0 u

theorem through :
    rel (stack S V W) (sumHop S (attached g k p r) (extra u) (both a b)) =
      ∑ j : Leads G S.m, (signal S u j-1) •
        complexify (tensor (endOf S a true p j) (endOf S b false r j)) := by
  rw [sumHop,Fintype.sum_sum_type,rename_add]
  have h : (∑ i : E ⊕ F, channel S (both a b) (attached g k p r (.inl i)).1
      (attached g k p r (.inl i)).2 (extra u (.inl i))) = 0 := by
    simp only [extra,Sum.elim_inl,Pi.zero_apply,channel,changeHop,pulse,
      mul_zero,zero_div,Complex.exp_zero,sub_self,zero_smul,sum_const_zero]
  rw [h,show rel (stack S V W) (0:COp (Space S (V ⊕ W))) = 0 from rfl,zero_add]
  simp only [Fintype.sum_prod_type (α₁:=G),Fintype.sum_prod_type (α₁:=Bool),
    Fintype.sum_prod_type (α₁:=Fin S.m),attached,extra,Sum.elim_inr,channel,changeHop,
    rel_sum,rel_scale,rename_real]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun γ _ => ?_
  exact congrArg (fun A => (pulse (u i) d-1) • complexify A)
    (cross_arrow (K:=S.K) a b (p i,l,j) (r i,!l,j) d γ)

end Bend
end HH
