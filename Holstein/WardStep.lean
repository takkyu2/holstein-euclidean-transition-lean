module

public import Holstein.GaugeHop
public import Holstein.BendJW

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} (p : Site X → ℝ)


theorem positive_step (γ : Bool) (h : JW e (directed K γ) x y ≠ 0) :
    height p x - height p y = Gauge.slope p e := by
  obtain ⟨q,r⟩ := JW_ne h
  have f : ({left e,right e} : Finset (Site X)) ⊆ univ := subset_univ _
  rw [height,height,← Finset.sum_sub_distrib,← sum_subset f,sum_pair (lr _ _)]
  · simp only [directed,tensor,of_apply,mul_diagonal,transpose_apply,view] at r
    have u := Marks.annihilates γ (x:=y (left e)) (y:=x (left e))
      (left_ne_zero_of_mul (left_ne_zero_of_mul r))
    have v := Marks.annihilates γ (x:=x (right e)) (y:=y (right e)) (right_ne_zero_of_mul r)
    rw [Gauge.slope,← u,← v]
    ring
  intro i _ a
  simp only [mem_insert,mem_singleton,not_or] at a
  rw [← congrFun q i,put_off a,sub_self]

theorem move (r γ : Bool) (h : JW e (Bridge.inbound K r γ) x y ≠ 0) :
    height p x - height p y = sign r * Gauge.slope p e := by
  cases r
  · simpa only [show sign false = 1 by rfl,one_mul] using
      (positive_step p γ (x:=x) (y:=y) (e:=e) h)
  rw [show Bridge.inbound K true γ = (directed K γ)ᵀ by rfl,← JW_T,transpose_apply] at h
  rw [show sign true = -1 by rfl,neg_one_mul,← positive_step p γ h,neg_sub]

end Ward
end HH
