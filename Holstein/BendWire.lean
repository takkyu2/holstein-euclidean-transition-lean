module

public import Holstein.BendJW
public import Holstein.BendProfile
public import Holstein.NeedleCross

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

open Period
variable {d L m K : ℕ} [NeZero L] [NeZero m] (h : 3 ≤ L)
    (F : Roads d L → ℝ)


open Product
variable (S : Trial ρ₀) [NeZero S.m]

theorem idle_hop {X : Type} [Fintype X] [DecidableEq X] (o : Layout X) (x y : X) :
    changeHop K o x y 0 = 0 := by
  simp only [changeHop,pulse,mul_zero,zero_div,Complex.exp_zero,sub_self,zero_smul,sum_const_zero]

theorem fuse (s : ℂ) :
    rel (change (arrange d m L))
      (kineticC K (Z8.wire d m L) (peierls (Bend.attach F m) s) -
        kineticC K (Z8.wire d m L) (fun _ _ => 1)) =
    ∑ e : Edge (Z8.Index d m L), Z8.wire d m L e •
      changeHop K (physical d m L) (e.1.1,false,e.1.2) (e.2.1,true,e.2.2)
        (s * Bend.attach F m e) := by
  simp only [kineticC,← sum_sub_distrib,← smul_sub,rel_sum,rel_scale]
  exact sum_congr rfl fun e _ => congrArg (Z8.wire d m L e • ·) (assigned_change _ _ _)

include h in
theorem deviation (s : ℂ) :
    rel (change (arrange d S.m L))
      (kineticC S.K (Z8.wire d S.m L) (peierls (Bend.attach F S.m) s) -
        kineticC S.K (Z8.wire d S.m L) (fun _ _ => 1)) =
    sumHop S (streets d L) (Needle.route s F) (physical d S.m L) := by
  rw [fuse]
  let A := fun x y : Z8.Index d S.m L =>
    changeHop S.K (physical d S.m L) (x.1,false,x.2) (y.1,true,y.2)
      (s * Bend.attach F S.m (x,y))
  change (∑ e, Z8.wire d S.m L e • A e.1 e.2) = _
  rw [Period.entire h A]
  have j (i : Roads d L) :
      link F (streets d L i).1 (streets d L i).2 = F i := ahead h F i.1 i.2
  have k (i : Roads d L) :
      link F (streets d L i).2 (streets d L i).1 = -F i := (back F _ _).trans (congrArg Neg.neg (j i))
  simp only [A,Bend.attach,stay,Complex.ofReal_zero,mul_zero,idle_hop,sum_const_zero,zero_add,
    j,k,Complex.ofReal_neg,mul_neg,reverse,sumHop,Needle.route,channel,Fintype.sum_bool]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm,← sum_add_distrib]
  rfl

end Bend
end HH
