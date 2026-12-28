module

public import Holstein.WebCollateral
public import Holstein.Net

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}
variable [Fintype I] [DecidableEq V] {cost : I → ℝ}

variable (G : Gas.Net V)

def fan (G : Gas.Net V) (R : I → Finset V) := fun a => G.halo (R a)

omit [DecidableEq V] in
theorem on_touch : a ∈ touch R i ↔ i ∈ R a := by simp [touch]

theorem local_sum {r : I → ℝ} (n : ∀ a, 0 ≤ r a) {K : ℝ}
    (u : ∀ i, ∑ a ∈ touch R i, r a ≤ K) (b : 0 ≤ K) (i : V) :
    ∑ a ∈ touch (fan G R) i, r a ≤ 7*K := by
  have y : touch (fan G R) i ⊆ (G.stars i).biUnion (touch R) := by
    intro a p
    obtain ⟨j,k,e⟩ := G.halo_mem.mp ((on_touch (R:=fan G R)).mp p)
    exact mem_biUnion.mpr ⟨j,G.sym e,on_touch.mpr k⟩
  let s (a : I) (j : V) := if a ∈ touch R j then r a else 0
  have h (a) (j) : 0 ≤ s a j := by unfold s;split;exact n _;exact le_rfl
  refine le_trans (b:=∑ a ∈ touch (fan G R) i, ∑ j ∈ G.stars i, s a j) ?_ ?_
  · refine sum_le_sum fun a w => ?_
    obtain ⟨j,g,k⟩ := mem_biUnion.mp (y w)
    exact (show r a = s a j from (ite_eq_left k).symm).trans_le
      (single_le_sum (f:=s a) (fun _ _ => h _ _) g)
  rw [sum_comm]
  have k (j : V) : ∑ a ∈ touch (fan G R) i, s a j ≤ K := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => h _ _)).trans ?_
    simp only [s,← sum_filter (fun a => a ∈ touch R j) r,
      show univ.filter (· ∈ touch R j) = touch R j by ext; simp]
    exact u j
  refine (sum_le_sum fun j _ => k j).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree i) b

def Gentle (G : Gas.Net V) (f : V → ℝ) :=
  ∀ i, ∀ j ∈ G.stars i, |f i - f j| ≤ 1

def Pays (R : I → Finset V) (f : V → ℝ) (price : I → ℝ) :=
  ∀ a, ∀ i ∈ R a, ∀ j ∈ R a, (7:ℝ)*(R a).card * exp (2 + (f i-f j)) ≤ exp (price a)

end Wall.Web
end HH
