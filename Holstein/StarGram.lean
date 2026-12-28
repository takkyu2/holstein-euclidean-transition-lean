module

public import Holstein.Subweight

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas

variable {V P : Type} [DecidableEq V] [Fintype P]

def bit (T : Finset V) (i : V) := decide (i ∈ T)
def cross (k : Bool → Bool → ℂ) :=
  (k true true - k true false) - (k false true - k false false)

theorem switch_product (S : Finset V) (k : V → Bool → ℂ) :
    mob (fun T => ∏ i ∈ S, k i (bit T i)) S = ∏ i ∈ S, (k i true - k i false) := by
  induction S using Finset.induction_on with
  | empty => simp [mob_empty]
  | @insert i S g ih =>
    rw [mob_insert _ g,prod_insert g,sub_mul]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [← ih,← mob_scale]
      apply mob_eq
      intro T u
      rw [prod_insert g]
      simp only [bit,mem_insert_self,decide_true]
      exact congrArg (_ * ·) (prod_congr rfl fun j h => by
        simp [mem_insert,show j ≠ i from fun e => g (e ▸ h)])
    · rw [← ih,← mob_scale]
      apply mob_eq
      intro T u
      rw [prod_insert g]
      simp [bit,show i ∉ T from fun t => g (u t)]

theorem switch_square (S : Finset V) (f : Finset V → Finset V → ℂ)
    (k : V → Bool → Bool → ℂ) (z : ℂ)
    (e : ∀ T ⊆ S, ∀ U ⊆ S, f T U = z * ∏ i ∈ S, k i (bit T i) (bit U i)) :
    mob (fun T => mob (f T) S) S = z * ∏ i ∈ S, cross (k i) := by
  rw [mob_eq (g:=fun T => z * ∏ i ∈ S, (k i (bit T i) true - k i (bit T i) false)) (A:=S)
    (f:=fun T => mob (f T) S) ?_,mob_scale]
  · exact congrArg (z * ·) (switch_product S (fun i b => k i b true - k i b false))
  · intro T h
    rw [mob_eq (e T h),mob_scale]
    exact congrArg (z * ·) (switch_product S (fun i => k i (bit T i)))

omit [DecidableEq V] in
theorem mob_types (f : Finset V → ℂ) (S : Finset V) :
    mob f S = ∑ i : ↥S.powerset, (-1:ℂ)^(S.card - i.val.card) * f i.val :=
  (sum_coe_sort S.powerset (fun i => (-1:ℂ)^(S.card - i.card) * f i)).symm

omit [DecidableEq V] in
theorem mob_schwarz (a : Side P) (b : Finset V → Side P) (S : Finset V) :
    ‖mob (fun T => pairTrace a (b T)) S‖^2 ≤
      ‖pairTrace a a‖ * ‖mob (fun T => mob (fun U => pairTrace (b T) (b U)) S) S‖ := by
  let c := fun i : ↥S.powerset => (-1:ℂ)^(S.card-i.val.card)
  have l := cut_norm (fun _ : Unit => a) (fun i : ↥S.powerset => b i.val) (fun _ => 1) c
  simp only [bilinear,c,Fintype.sum_unique,map_one,one_mul,map_pow,map_neg] at l
  simp only [mob_types,Finset.mul_sum,← mul_assoc]
  exact l

end Fold
end HH
