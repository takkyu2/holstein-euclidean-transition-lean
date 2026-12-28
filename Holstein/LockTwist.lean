module

public import Holstein.LockSigns

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (l : Bool) (a : Bits I) (c : Bits J)


omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem still {A : Op I} {B : Op J} (x : Homog a false A) (y : Homog c false B) :
    twist (phase l a c) (tensor A B) = tensor A B := by
  apply twist_fixed (square l a c)
  intro i j h
  exact frozen l a c x y (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

omit [Fintype I] [Fintype J] in
theorem stationary {A : Op I} {B : Op J} (x : Homog a false A) (y : Homog c false B) :
    twist (phase l a c) (apart A B) = apart A B := by
  have e : Homog a false (1:Op I) := ⟨id_grade _,id_grade _⟩
  have f : Homog c false (1:Op J) := ⟨id_grade _,id_grade _⟩
  rw [apart,twist_add,still l a c x f,still l a c e y]

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem change_L {A : Op I} (x : Homog a true A) :
    twist (phase l a c) (tensor A (1:Op J)) =
      tensor A (if l then diagonal c.total else 1) := by
  ext ⟨i,j⟩ ⟨k,n⟩
  by_cases d : j=n
  · subst n
    by_cases v : A i k = 0
    · simp [twist_at,tensor,v]
    cases l
    · have r : phase false a c (i,j) = phase false a c (k,j) := by simp [phase,x.2.keep v]
      rw [twist_at,r,square _ _ _ _,one_mul];rfl
    simp only [twist_at,tensor,of_apply,Matrix.one_apply,↓reduceIte,mul_one,
      diagonal_apply,phase,ratio (x.1.neg v) (a.one.dichotomy k)]
    ring
  cases l <;> simp [twist_at,tensor,Matrix.one_apply,d]

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem change_R {B : Op J} (y : Homog c true B) :
    twist (phase l a c) (tensor (1:Op I) B) =
      tensor (if l then 1 else diagonal a.total) B := by
  ext ⟨i,j⟩ ⟨k,n⟩
  by_cases d : i=k
  · subst k
    by_cases v : B j n = 0
    · simp [twist_at,tensor,v]
    cases l
    · simp only [twist_at,tensor,of_apply,Matrix.one_apply,↓reduceIte,one_mul,
        diagonal_apply,phase,ratio (y.1.neg v) (c.one.dichotomy n),Bool.false_eq_true]
    have r : phase true a c (i,j) = phase true a c (i,n) := by simp [phase,y.2.keep v]
    rw [twist_at,r,square _ _ _ _,one_mul];rfl
  cases l <;> simp [twist_at,tensor,Matrix.one_apply,d]

end Lock
end HH
