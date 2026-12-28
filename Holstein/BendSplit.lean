module

public import Holstein.BendRename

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


theorem left_arrow (a : Layout (V × X)) (b : Layout (W × X)) (x y : V × X) (r γ : Bool) :
    rel (cut V W X (Ion K)) (arrow K (both a b) (L W x) (L W y) r γ) =
      tensor (arrow K a x y r γ) 1 := by
  cases r <;> simp only [arrow,ite_true,Bool.false_eq_true,ite_false,rel_mul,rel_T,
    mode_L,ten_T,transpose_one,ten_mul,Matrix.one_mul]

theorem right_arrow (a : Layout (V × X)) (b : Layout (W × X)) (x y : W × X) (r γ : Bool) :
    rel (cut V W X (Ion K)) (arrow K (both a b) (R V x) (R V y) r γ) =
      tensor 1 (arrow K b x y r γ) := by
  have d : (Join.P (V × X) K)ᵀ = Join.P (V × X) K := diagonal_transpose _
  cases r <;> simp only [arrow,ite_true,Bool.false_eq_true,ite_false,rel_mul,rel_T,
    mode_R,ten_T,d,ten_mul,PP]

omit [Fintype V] [Fintype W] [DecidableEq V] [Fintype E] in
theorem sum_L (s : Finset E) (B : E → COp V) :
    box (∑ i ∈ s, B i) (1:COp W) = ∑ i ∈ s, box (B i) 1 := by
  ext i j;simp only [box_at,Matrix.sum_apply,Finset.sum_mul]

omit [Fintype V] [Fintype W] [DecidableEq W] [Fintype E] in
theorem sum_R (s : Finset E) (B : E → COp W) :
    box (1:COp V) (∑ i ∈ s, B i) = ∑ i ∈ s, box 1 (B i) := by
  ext i j;simp only [box_at,Matrix.sum_apply,Finset.mul_sum]

theorem inner (u : E → ℂ) (v : F → ℂ) :
    rel (stack S V W) (sumHop S (blocks g k) (Sum.elim u v) (both a b)) =
      box (sumHop S g u a) 1 + box 1 (sumHop S k v b) := by
  simp only [sumHop,Fintype.sum_sum_type,blocks,Sum.elim_inl,Sum.elim_inr,rename_add,
    channel,changeHop,rel_sum,rel_scale,rename_real,sum_L,sum_R]
  refine congrArg₂ (·+·) ?_ ?_
  · refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun r _ => sum_congr rfl fun γ _ => ?_
    erw [show rel (stack S V W) _ = _ from
        left_arrow (K:=S.K) a b ((g i).1,l,j) ((g i).2,!l,j) r γ,box_embed,cIdentity]
    ext;simp [box_at,mul_assoc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun γ _ => ?_
  erw [show rel (stack S V W) _ = _ from
      right_arrow (K:=S.K) a b ((k i).1,l,j) ((k i).2,!l,j) r γ,box_embed,cIdentity]
  ext;simp only [box_at,Matrix.smul_apply,smul_eq_mul];ring

end Bend
end HH
