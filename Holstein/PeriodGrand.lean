module

public import Holstein.PeriodTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d L m K : ℕ} [NeZero m] [NeZero L]


theorem conserve {X : Type} [Fintype X] [DecidableEq X] (K : ℕ)
    (w : Edge X → ℝ) (t μ : ℝ) (i j : Basis X K) (q : total i ≠ total j) :
    HH.ham K w t μ i j = 0 := by
  have n : i ≠ j := fun a => q (by rw [a])
  have f (e : Edge X) : JW e (hop K) i j = 0 :=
    by_contra (fun h => q (total_hop h))
  simp [HH.ham,kinetic,Matrix.sum_apply,n,f]

theorem change_mu {X : Type} [Fintype X] [DecidableEq X] (K : ℕ)
    (w : Edge X → ℝ) (t μ β δ : ℝ) :
    Macro.part (HH.ham K w t (μ+δ)) β =
      ∑ i, exp (β*δ*total i) * kernel (HH.ham K w t μ) β i i := by
  have d : HH.ham K w t (μ+δ) = HH.ham K w t μ - δ • diagonal total := by
    rw [HH.ham,HH.ham,add_smul,sub_add_eq_sub_sub]
  rw [← kernel_trace (ham_sym ..),d,kernel_field (ham_sym ..) (conserve K w t μ)]
  simp only [trace,diag_apply,diagonal_mul]

def slope (D : Book ρ₀) := jump D.x D.y D.s

def atU (R : Trial ρ₀) (u : ℝ) :=
  tunedField (Fin R.m) R.D.c (R.D.h R.m) (slope R.D) u

def increment (R : Trial ρ₀) (u : ℝ) :=
  Z8.field R.m R.t (u/(R.D.c * size (Fin R.m) * slope R.D))

theorem offset (R : Trial ρ₀) (u : ℝ) :
    Z8.field R.m R.t (atU R u) =
      Z8.field R.m R.t (R.D.h R.m) + increment R u := by
  unfold atU increment tunedField Z8.field
  rw [mul_add]

theorem chart (R : Trial ρ₀) [NeZero R.m] (h : 0 < R.t) (u x : ℝ) :
    R.time * increment R u * x = u / slope R.D * (x/R.m) := by
  have c := R.D.positive
  have p : 0 < slope R.D := R.D.slope
  have j := J_pos
  have m : 0 < (R.m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  simp only [Trial.time,increment,Z8.field,Z8.scale,spinBeta,size,Fintype.card_fin]
  field_simp

end Period
end HH
