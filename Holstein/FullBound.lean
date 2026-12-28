module

public import Holstein.PriceShift

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical


variable {B : ℝ}

omit [Fintype S] in
theorem raw_bound (h : M.LocalBound B) (c : M.dirs.card ≤ 3) (x : V → S) :
    |M.energy univ x| ≤ size V*(4*B) := by
  have u := abs_le.mp (M.body_bound h univ x)
  have v := M.expense_le h x M.links
  have l : 0 ≤ ∑ e ∈ M.links, M.expense x e := sum_nonneg fun _ _ => M.nonneg ..
  have r : (M.links.card:ℝ) ≤ size V * 3 := by
    rw [links,card_product,card_univ,size]
    exact_mod_cast Nat.mul_le_mul_left (Fintype.card V) c
  rw [energy,M.full_inner]
  rw [card_univ] at u
  change - (size V * B) ≤ _ ∧ _ ≤ size V * B at u
  have q := mul_nonneg (size_pos V).le h.nn
  apply abs_le.mpr
  constructor <;> linarith only [l,u.1,u.2,v,q,mul_le_mul_of_nonneg_right r h.nn]

theorem free_bound [Nonempty S] (h : M.LocalBound B) (c : M.dirs.card ≤ 3) :
    M.pressure ≤ log (size S) + 4*B := by
  have f : ∃ _ : V → S, True := ⟨Classical.arbitrary _,trivial⟩
  have t : normZ (M.energy univ) (fun _ => True) ≤ ∑ _ : V → S, exp (size V * (4*B)) := by
    refine sum_le_sum fun x _ => ?_
    rw [share,ite_eq_left trivial,exp_le_exp]
    exact (abs_le.mp (M.raw_bound h c x)).2
  rw [pressure,div_le_iff₀ (size_pos V)]
  refine (log_le_log (normZ_pos _ f) t).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow,
    log_mul (pow_ne_zero _ (show (Fintype.card S:ℝ) ≠ 0 from (size_pos S).ne')) (exp_pos _).ne',log_exp,log_pow]
  unfold size
  ring

end Model

end Wall
end HH
