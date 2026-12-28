module

public import Holstein.Coincidence

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} [NeZero m]
    {C : ℝ} {f : (I → Fin m) → ℂ}

theorem mean_bias (a : Symmetric f) (b : ∀ x, ‖f x‖ ≤ C) (x : I → Fin m) :
    ‖f x - univ.expect f‖ ≤ (2*C)*(bill x + collision (Fintype.card I) m) := by
  have p := norm_expect (fun y => f x - f y)
  rw [expect_sub_distrib,expect_const univ_nonempty] at p
  refine p.trans ((expect_le_expect fun y _ => (point_bound a b x y).1).trans_eq ?_)
  rw [← mul_expect,expect_add_distrib,expect_const univ_nonempty,bill_mean]

omit [NeZero m] in
theorem cost_free (x : I → Fin m) (h : Function.Injective x) : bill x = 0 := by
  have g (i : I) : repeats x i = 0 :=
    sum_eq_zero fun j hj => ite_eq_right fun e => ne_of_mem_erase hj (h e).symm
  simp [bill,g]

theorem distinct_bias (a : Symmetric f) (b : ∀ x, ‖f x‖ ≤ C) (x : I → Fin m)
    (h : Function.Injective x) :
    ‖f x - univ.expect f‖ ≤ (2*C)*collision (Fintype.card I) m := by
  simpa only [cost_free x h,zero_add] using mean_bias a b x

theorem mean_square (a : Symmetric f) (b : ∀ x, ‖f x‖ ≤ C) :
    univ.expect (fun x => ‖f x - univ.expect f‖^2) ≤
      8*C^2*collision (Fintype.card I) m := by
  have d (x : I → Fin m) :
      ‖f x - univ.expect f‖^2 ≤ (2*C)^2*(bill x + collision (Fintype.card I) m) := by
    have p := square_expect (fun y => f x - f y)
    rw [expect_sub_distrib,expect_const univ_nonempty] at p
    refine p.trans ((expect_le_expect fun y _ => (point_bound a b x y).2).trans_eq ?_)
    rw [← mul_expect,expect_add_distrib,expect_const univ_nonempty,bill_mean]
  refine (expect_le_expect fun x _ => d x).trans_eq ?_
  rw [← mul_expect,expect_add_distrib,expect_const univ_nonempty,bill_mean]
  ring

def headLabel (j : Fin m) (x : I → Fin m) (i : Option I) : Fin m := i.elim j x

variable {g : (Option I → Fin m) → ℂ}

theorem pin (s : Symmetric g) (j : Fin m) :
    univ.expect (fun x => ‖g (headLabel j x) - univ.expect g‖^2) =
    univ.expect (fun y => ‖g y - univ.expect g‖^2) := by
  let r := Equiv.piOptionEquivProd (α:=I) (β:=fun _ => Fin m)
  let u (x : Option I → Fin m) := ‖g x - univ.expect g‖^2
  have a (i : Fin m) :
      univ.expect (fun x => u (headLabel j x)) = univ.expect (fun x => u (r.symm (i,x))) := by
    let τ := Equiv.swap j i
    refine Fintype.expect_equiv (Equiv.piCongrRight fun _ : I => τ) _ _ fun x => ?_
    have e : r.symm (i,(Equiv.piCongrRight fun _ : I => τ) x) = τ ∘ headLabel j x := by
      funext k
      cases k with
      | none => exact (Equiv.swap_apply_left j i).symm
      | some k => rfl
    simp only [u,e,s τ]
  rw [← Fintype.expect_equiv r.symm (fun v => u (r.symm v)) u (fun _ => rfl),
    ← univ_product_univ,expect_product]
  simp_rw [← a]
  rw [expect_const univ_nonempty]

theorem pinned_mean_square (a : Symmetric g) (b : ∀ x, ‖g x‖ ≤ C) (j : Fin m) :
    univ.expect (fun x => ‖g (headLabel j x) - univ.expect g‖^2) ≤
      8*C^2*collision (Fintype.card I+1) m := by
  rw [pin a]
  simpa only [Fintype.card_option] using mean_square a b

end Mark
end HH
