module

public import Holstein.Fock09

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Twist


variable {I : Type} [Fintype I] {S : I → I → ℝ}

/-- The product is over unordered pairs of occupied odd modes.
The auxiliary rank only chooses a representative of each pair. -/
def gauge (S : I → I → ℝ) (s : I → Bool) :=
  ∏ x, ∏ y, if rank x < rank y ∧ s x ∧ s y then S x y else 1

def row (S : I → I → ℝ) (s : I → Bool) (u : I) :=
  ∏ y, if s y then S u y else 1

theorem r_inj : Function.Injective (@rank I _) :=
  fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)

theorem gauge_sq (h : ∀ i j, S i j * S i j = 1) (s : I → Bool) :
    gauge S s * gauge S s = 1 := by
  rw [gauge,← Finset.prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact prod_eq_one fun j _ => by split <;> simp [h]

theorem gauge_flip [DecidableEq I] (hs : ∀ i j, S i j = S j i) (hd : ∀ i, S i i = 1)
    (hp : ∀ i j, S i j * S i j = 1)
    (s t : I → Bool) (u : I) (f : s u ≠ t u) (g : ∀ i, i ≠ u → s i = t i) :
    gauge S s * gauge S t = row S s u := by
  let a (i j : I) := if i = u ∧ rank i < rank j ∧ s j then S i j else 1
  let b (i j : I) := if j = u ∧ rank i < rank j ∧ s i then S j i else 1
  have e (i j : I) :
      (if rank i < rank j ∧ s i ∧ s j then S i j else 1) *
      (if rank i < rank j ∧ t i ∧ t j then S i j else 1) = a i j * b i j := by
    by_cases h : rank i < rank j
    · have n : i ≠ j := fun q => h.ne (congrArg rank q)
      by_cases x : i = u
      · subst i
        rw [← g j (Ne.symm n)]
        cases c : s u <;> cases d : t u <;> simp [a,b,h,c,d,Ne.symm n] at f ⊢
      by_cases y : j = u
      · subst j
        rw [← g i n]
        cases c : s u <;> cases d : t u <;> simp [a,b,h,c,d,n,hs u i] at f ⊢
      rw [← g i x,← g j y]
      simp only [a,b,x,y,false_and,ite_false,mul_one]
      split <;> simp [hp]
    · simp [a,b,h]
  unfold gauge
  rw [← prod_mul_distrib]
  simp_rw [← prod_mul_distrib,e,prod_mul_distrib]
  rw [Finset.prod_comm (f:=a)]
  simp only [a,b,ite_and,Fintype.prod_ite_eq']
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases lt_trichotomy (rank u) (rank i) with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · rw [r_inj h]
    simp [hd]
  · simp [h,not_lt_of_ge h.le]

theorem gauge_hop [DecidableEq I] (hs : ∀ i j, S i j = S j i) (hd : ∀ i, S i i = 1)
    (hp : ∀ i j, S i j * S i j = 1)
    (s t : I → Bool) (u v : I) (h : u ≠ v) (p : S u v = 1)
    (a : s u ≠ t u) (b : s v ≠ t v)
    (g : ∀ i, i ≠ u → i ≠ v → s i = t i) :
    gauge S s * gauge S t = row S s u * row S s v := by
  let r := Function.update s u (t u)
  have hu : r u = t u := Function.update_self ..
  have hr (i : I) (q : i ≠ u) : r i = s i := Function.update_of_ne q _ _
  have e : row S r v = row S s v := by
    refine prod_congr rfl fun j _ => ?_
    by_cases q : j = u
    · simp [q,hs v u,p]
    · rw [hr j q]
  rw [← e,← gauge_flip hs hd hp s r u (hu.symm ▸ a) (fun i q => (hr i q).symm),
    ← gauge_flip hs hd hp r t v (by rw [hr v h.symm]; exact b) (fun i q => by
      by_cases n : i = u
      · exact n.symm ▸ hu
      · exact (hr i n).trans (g i n q))]
  rw [← mul_assoc, mul_assoc (gauge S s), gauge_sq hp, mul_one]

end Twist
end HH
