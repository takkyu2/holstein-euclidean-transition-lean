module

public import Holstein.MarginalLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]

variable (p : Dist (V → S)) {A B : Finset V} {x y : V → S}

open scoped Classical


def slice (p : Dist (V → S)) (A : Finset V) (x : V → S) (i : V) (a : S) :=
  p.prob fun y => Same A x y ∧ y i = a

def forecast (p : Dist (V → S)) (A : Finset V) (x : V → S) (i : V) (a : S) :=
  slice p A x i a / cyl p A x

theorem slice_same (h : Same A x y) (i : V) : slice p A x i = slice p A y i := by
  have k : Same A x = Same A y := funext fun _ =>
    propext ⟨fun g => h.symm.trans g,fun g => h.trans g⟩
  funext a
  rw [slice,slice,k]

theorem forecast_same (h : Same A x y) (i : V) :
    forecast p A x i = forecast p A y i := by
  funext a
  rw [forecast,forecast,slice_same p h,cyl_congr p h]

theorem slice_insert (A : Finset V) (x : V → S) (i : V) :
    slice p A x i (x i) = cyl p (insert i A) x := by
  have h : (fun y => Same A x y ∧ y i = x i) = Same (insert i A) x := by
    funext y
    simp only [Same,Finset.forall_mem_insert]
    grind
  rw [slice,h,cyl]

theorem forecast_nn (A : Finset V) (x : V → S) (i : V) (a : S) :
    0 ≤ forecast p A x i a := div_nonneg (p.prob_nn _) (cyl_nn ..)

theorem forecast_pos (A : Finset V) {x : V → S} (hx : 0 < p.w x) (i : V) :
    0 < forecast p A x i (x i) := by
  rw [forecast,slice_insert]
  exact div_pos (cyl_pos p _ hx) (cyl_pos p _ hx)

theorem by_symbol (A : Finset V) (x : V → S) (i : V) (g : S → ℝ) :
    (∑ a, slice p A x i a * g a) =
      p.avg fun y => if Same A x y then g (y i) else 0 := by
  simp only [slice,Dist.prob_formula,sum_mul,Dist.avg]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Same A x y <;> simp [h]

theorem forecast_sum (A : Finset V) {x : V → S} (hx : 0 < p.w x) (i : V) :
    ∑ a, forecast p A x i a = 1 := by
  have h := by_symbol p A x i fun _ => 1
  simp only [mul_one] at h
  rw [show ∑ a, forecast p A x i a = (∑ a, slice p A x i a)/cyl p A x from
    (Finset.sum_div ..).symm,h]
  exact div_self (cyl_pos p _ hx).ne'

theorem cond_symbol (A : Finset V) (x : V → S) (i : V) {g : (V → S) → S → ℝ}
    (h : ∀ y, Same A x y → g y = g x) :
    p.avg (fun y => if Same A x y then g y (y i) else 0) / cyl p A x =
      ∑ a, forecast p A x i a * g x a := by
  have v : p.avg (fun y => if Same A x y then g y (y i) else 0) =
      p.avg (fun y => if Same A x y then g x (y i) else 0) :=
    p.eq fun y _ => by
      split
      · next u => rw [h y u]
      · rfl
  rw [v,← by_symbol p A x i (g x),sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _ |>.symm

end Wall
end HH
