module

public import Holstein.PeriodSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {n : ℤ}


open Phase.Color

def slice (R : Trial ρ₀) (a : Color) (n : ℤ) :=
  sectionOp (Port.uncut ρ₀ (Fin R.m) (wc R.D.x R.D.y) R.D.s.2 a n) R.K

def mark (R : Trial ρ₀) (a : Color) (θ : ℝ) :=
  ∑ n ∈ modes R.m, wave θ n • complexify (slice R a n)

def chargeZ (R : Trial ρ₀) (s : Basis (Fin R.m) R.K) :=
  readZ (number s)

theorem charge_eq (R : Trial ρ₀) (s : Basis (Fin R.m) R.K) :
    (chargeZ R s).1 + (chargeZ R s).2 = total s / R.m := by
  rw [chargeZ,readZ,total,Fintype.sum_prod_type,Fintype.sum_bool,add_comm,add_div]
  simp only [size,Fintype.card_fin];rfl

theorem mark_sum (R : Trial ρ₀) (s : 2*R.m < N) (a : Color) (i j : Basis (Fin R.m) R.K) :
    ∑ v : Tri.Dial N, mark R a (Tri.arg v) i j =
      (2*N:ℂ) * complexify (slice R a 0) i j := by
  simp only [mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single_of_mem (0:ℤ) (show 0 ∈ modes R.m by simp [modes])]
  · rw [dial_sum _ s (by simp [modes]),ite_eq_left rfl]
  intro n h d
  rw [dial_sum _ s h,ite_eq_right d,zero_mul]

theorem zeros (R : Run) (i j : Basis (Fin R.m) R.K) :
    ∑ a : Color, complexify (slice R a 0) i j =
      (1 : COp (Basis (Fin R.m) R.K)) i j := by
  have f := congrArg (fun A : Op (Infinity (Fin R.m)) => A (number i) (number j))
    (axial_modes (Fin R.m) (wc R.D.x R.D.y) R.D.s.2)
  have c (g : Color → ℂ) : ∑ a, g a = g cp + g cm + g sc := by
    change ∑ a ∈ ({cp,cm,sc} : Finset Color), g a = _
    simp [add_assoc]
  rw [c]
  simp only [Matrix.add_apply,Matrix.one_apply,number_inj.eq_iff] at f
  simp only [slice,Port.uncut,sectionOp,complexify,map_apply,submatrix_apply,← Complex.ofReal_add,f]
  simp [Matrix.one_apply,apply_ite Complex.ofReal]

end Period
end HH
