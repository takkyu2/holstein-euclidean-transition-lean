module

public import Holstein.PeriodLayout

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d L m K : ℕ} [NeZero m] [NeZero L]


omit [NeZero m] [NeZero L] in
theorem arranged (x y : Z8.Index d m L) :
    rel (change (arrange d m L)) (JW (x,y) (hop K)) =
      hopMode K (physical d m L) (x.1,false,x.2) (y.1,true,y.2) := by
  rw [← physical_hop]
  exact change_hop (arrange d m L) (standard _) (x.1,false,x.2) (y.1,true,y.2)

variable (R : Trial ρ₀) [NeZero R.m]

theorem tran (h : 3 ≤ L) (d : ℕ) :
    rel (change (arrange d R.m L)) (kinetic R.K (Z8.wire d R.m L)) =
      Sew.flow R (streets d L) (physical d R.m L) := by
  have b := entire (d:=d) (m:=R.m) h (fun x y => JW (x,y) (hop R.K))
  change kinetic R.K (Z8.wire d R.m L) = _ at b
  rw [b]
  simp only [rel_plus,rel_sum,arranged,Sew.flow,Sew.home,left,right]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Sew.bridge,Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [add_comm,hop_swap R.K _ ((streets d L i).2,false,j)]
  rfl

omit [NeZero R.m] in
theorem clock : R.time = Z8.beta R.D.c R.m R.t := by
  simp only [Trial.time,spinBeta,size,Fintype.card_fin,Z8.beta,Z8.scale,div_eq_mul_inv,mul_inv]
  ring

end Period
end HH
