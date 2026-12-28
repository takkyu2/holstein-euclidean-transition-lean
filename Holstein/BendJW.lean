module

public import Holstein.BendTime
public import Holstein.ResponseZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]


theorem physical_arrow (e : Edge X) (r γ : Bool) :
    arrow K (standard X) (left e) (right e) r γ = JW e (Bridge.inbound K r γ) := by
  have a : (mode K (standard X) (left e) γ)ᵀ * mode K (standard X) (right e) γ =
      JW e (directed K γ) := by
    have h := basic_order e
    have f : stringOf (K:=K) (along (standard X) (Sew.basic e) h).tail = string e :=
      funext (canonical_skip e)
    have j : Bundle.slot (left e) (leg K true γ) * Bundle.slot (right e) (leg K false γ) =
        Transition.place (Sew.basic e) (directed K γ) :=
      (tensor_link (Sew.basic e) (leg K true γ) (leg K false γ)).symm
    rw [step_pair K (standard X) (lr e e) h,line_mul _ _ _ _ (earlier _ (lr e e) h),
      j,JW,string_comm,← f]
    rfl
  cases r
  · exact a
  have t := congrArg Matrix.transpose a
  rw [transpose_mul,transpose_transpose,JW_T] at t
  exact t

open Period
variable {d L : ℕ}

theorem assigned (x y : Z8.Index d m L) (r γ : Bool) :
    rel (change (arrange d m L)) (JW (x,y) (Bridge.inbound K r γ)) =
      arrow K (physical d m L) (x.1,false,x.2) (y.1,true,y.2) r γ := by
  rw [← physical_arrow]
  exact rename_arrow (arrange d m L) (standard _) (x.1,false,x.2) (y.1,true,y.2) r γ

theorem assigned_change (x y : Z8.Index d m L) (u : ℂ) :
    rel (change (arrange d m L))
      (Product.edgeC K (x,y) (pulse u) - Product.edgeC K (x,y) (fun _ => 1)) =
      changeHop K (physical d m L) (x.1,false,x.2) (y.1,true,y.2) u := by
  simp only [Product.edgeC,← sum_sub_distrib,← sub_smul,rel_sum,rel_scale,rename_real,
    assigned,changeHop]

end Bend
end HH
