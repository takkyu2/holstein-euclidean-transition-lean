module

public import Holstein.LockCompose

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}


variable (o : Layout V) (x : V) (γ : Bool)

theorem odd_mode (K : ℕ) : Grade allSign true (mode K o x γ) := by
  intro i j h
  simp only [mode,Sew.line,mul_diagonal,slot_place] at h
  split at h
  · next p =>
    have e := annihilator_odd γ (a:=(i x).1) (b:=(j x).1) (left_ne_zero_of_mul
      (left_ne_zero_of_mul h))
    have d : ∏ z ∈ univ.erase x, sign (i z).1.1 = ∏ z ∈ univ.erase x, sign (j z).1.1 :=
      prod_congr rfl fun z b => by rw [(patch i j x).mp p z (mem_erase.mp b).1]
    simp only [allSign,stringOf,↓reduceIte]
    rw [← mul_prod_erase _ _ (mem_univ x),
      ← mul_prod_erase _ (fun z => sign (j z).1.1) (mem_univ x),e,d,neg_mul]
    rw [show sign true = -1 by rfl,neg_one_mul]
  simp at h

theorem arm_grade (l r : Bool) :
    Grade allSign true (arm K o l x r γ) := by
  have k := odd_mode o x γ K
  have e : Grade allSign false (Join.P V K) := diag_grade _ _
  cases l <;> cases r
  · exact k
  · rw [adj_arm];exact k.T
  · rw [arm_in];exact k.T.mul e
  rw [arm_out];exact e.mul k

theorem hop_grade (y : V) :
    Grade allSign false (hopMode K o x y) := by
  unfold hopMode
  exact grade_sum _ fun i _ => ((odd_mode o x i K).T.mul (odd_mode o y i K)).add
    ((odd_mode o y i K).T.mul (odd_mode o x i K))

end Lock
end HH
