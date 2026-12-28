module

public import Holstein.WallPayment

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}
variable [Fintype S] {δ K R η κ : ℝ} {r : Equiv.Perm S} {p : Dist (V → S)} {P : (V → S) → Prop}

def Credit (κ : ℝ) (B : Finset (V × V)) :=
  ∀ P, M.FixedEnds B P → normZ (M.energy univ) P ≤
    normZ (M.energy univ) (fun _ => True) * exp (-(B.card:ℝ)*κ)

theorem surplus (w : M.FixedEnds B P) (v : ∃ x, P x)
    (a : normZ (M.energy univ) (fun _ => True) * exp (-(B.card:ℝ)*κ) <
      normZ (M.energy univ) P)
    (h : ∀ A, A ⊆ M.links → B.card < A.card → M.Credit κ A) :
    M.Sparse B κ (boltz (M.energy univ) P v) := by
  refine M.sparse_of_records ?_
  intro E d t l
  rw [shares,div_le_iff₀ (normZ_pos _ v),mul_comm]
  let Q := fun x => P x ∧ E ⊆ M.flaws x ∧ M.Pattern E l x
  change normZ _ Q ≤ _
  by_cases z : ∃ x, Q x
  · obtain ⟨x,u⟩ := z
    have f := M.fix_more l w
    have g : B ∪ E ⊆ M.links := fun _ b => (M.in_flaws.mp (f.1 x u b)).1
    have n : (B ∪ E).card = B.card + E.card := card_union_of_disjoint d.symm
    have r := h _ g (by rw [n]; exact Nat.lt_add_of_pos_right (card_pos.mpr t)) Q f
    rw [n,Nat.cast_add,neg_add,add_mul,exp_add,← mul_assoc] at r
    exact r.trans (mul_le_mul_of_nonneg_right a.le (exp_pos _).le)
  rw [normZ_zero _ z]
  exact mul_nonneg (normZ_nn ..) (exp_pos _).le

theorem positive_size (a : normZ (M.energy univ) (fun _ => True) * exp (-(B.card:ℝ)*κ) <
    normZ (M.energy univ) P) : B.Nonempty := by
  by_contra t
  rw [not_nonempty_iff_eq_empty.mp t,card_empty,Nat.cast_zero,neg_zero,zero_mul,
    exp_zero,mul_one] at a
  exact a.not_ge (normZ_le _ (fun _ _ => trivial))

end Wall.Model
end HH
