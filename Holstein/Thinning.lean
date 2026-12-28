module

public import Holstein.GasPos

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : Net V} {w : Finset V → ℝ} {p : ℝ} {A B C D : Finset V} {i j : V}

def coin (p : ℝ) (A : Finset V) := p^A.card * (1-p)^(univ \ A).card

def inflate (p : ℝ) (w : Finset V → ℝ) (A : Finset V) := w A / p^A.card

theorem coin_nn (hp : 0 < p) (hl : p ≤ 1) (A : Finset V) : 0 ≤ coin p A :=
  mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hl) _)

theorem required (p : ℝ) (B : Finset V) :
    ∑ A, (if B ⊆ A then coin p A else 0) = p^B.card := by
  let g (i : V) : ℝ := if i ∈ B then 0 else 1-p
  have r (A : Finset V) :
      (if B ⊆ A then coin p A else 0) = (∏ _ ∈ A, p) * ∏ i ∈ univ \ A, g i := by
    by_cases h : B ⊆ A
    · have d : (∏ i ∈ univ \ A, g i) = ∏ _ ∈ univ \ A, (1-p) := by
        refine prod_congr rfl fun i hi => ?_
        exact ite_eq_right fun e => (mem_sdiff.mp hi).2 (h e)
      rw [ite_eq_left h,d,prod_const,prod_const,coin]
    obtain ⟨i,v,u⟩ := not_subset.mp h
    rw [ite_eq_right h,prod_eq_zero (s:=univ \ A)
      (mem_sdiff.mpr ⟨mem_univ i,u⟩) (show g i = 0 from ite_eq_left v),mul_zero]
  simp_rw [r]
  rw [← powerset_univ (α:=V),← Finset.prod_add (fun _ => p) g]
  have e (i : V) : p + g i = if i ∈ B then p else 1 := by unfold g;split <;> ring
  simp_rw [e]
  rw [← prod_filter,show univ.filter (· ∈ B) = B by ext; simp,prod_const]

end Gas.Net
end HH
