module

public import Holstein.Submodular

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]

variable (p : Dist (V → S)) {A B : Finset V} {x y : V → S}

open scoped Classical

variable {I : Type} [Fintype I]

theorem shearer_on (D : I → Finset V) {r : ℝ}
    (cov : ∀ v : V, (∑ i, if v ∈ D i then (1:ℝ) else 0) = r) (E : Finset V) :
    r * info p E ≤ ∑ i, info p (E ∩ D i) := by
  induction E using Finset.induction_on with
  | empty => simp [info_empty]
  | @insert v E _ ih =>
    let c := info p (insert v E) - info p E
    have l (i : I) :
        info p (E ∩ D i) + (if v ∈ D i then (1:ℝ) else 0) * c ≤
          info p (insert v E ∩ D i) := by
      by_cases h : v ∈ D i
      · have g : insert v E ∩ D i = insert v (E ∩ D i) := by ext u;simp;grind
        rw [ite_eq_left h,one_mul,g]
        exact (le_sub_iff_add_le'.mp (diminishing p inter_subset_left v))
      · have g : insert v E ∩ D i = E ∩ D i := by ext u;simp;grind
        rw [ite_eq_right h,zero_mul,add_zero,g]
    have h := sum_le_sum (s:=univ) fun i _ => l i
    rw [sum_add_distrib,← sum_mul,cov] at h
    unfold c at h
    linarith only [h,ih]

theorem shearer (D : I → Finset V) {r : ℝ}
    (cov : ∀ v : V, (∑ i, if v ∈ D i then (1:ℝ) else 0) = r) :
    r * info p univ ≤ ∑ i, info p (D i) := by
  simpa only [univ_inter] using shearer_on p D cov univ

theorem entropy_union (A B : Finset V) : info p (A ∪ B) ≤ info p A + info p B := by
  induction B using Finset.induction_on with
  | empty => simp [info_empty]
  | @insert v B _ ih =>
    have g : A ∪ insert v B = insert v (A ∪ B) := by ext;simp
    rw [g]
    linarith only [ih,diminishing p (show B ⊆ A ∪ B from subset_union_right) v]

omit [Fintype I] in
theorem entropy_parts (D : I → Finset V) (s : Finset I) :
    info p (s.biUnion D) ≤ ∑ i ∈ s, info p (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [info_empty]
  | @insert i s h ih =>
    rw [biUnion_insert,sum_insert h]
    exact (entropy_union p _ _).trans (add_le_add le_rfl ih)

end Wall
end HH
