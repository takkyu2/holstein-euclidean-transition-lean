module

public import Holstein.PortMotion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {A : Type} {l : Filter A} {m : A → ℕ} {q : A → Visits} {w : Text}
    {c H x y r : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}
    {g : A → Cell.Spin → ℝ} {G : Cell.Spin → ℝ}
variable {b : Bool}

theorem rotate_one (e : Single b c H x y s) (p : Pinned b c H x y s h) (z : Along l m q w)
    (u : MaskLimit l g G) (a : Bool) (n : ℕ) (v : Text)
    (d : (n:ℤ) * Phase.step a + Moment.total (v ++ w) = 0) :
    Tendsto (fun i => chrono c (h (m i)) (readOp (Fin (m i)) (g i) *
      (Phase.rotate (Fin (m i)) s.2 a ^ n * eval (Fin (m i)) v)) (q i)) l
      (𝓝 (pureValue x y s b
        (fun t => chargeRead G t * (ratio s.2 t ^ n * Moment.mono (v ++ w) t)))) := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add] at d
    simpa only [pow_zero,one_mul,pureValue,symmTest,test,classical,
      ite_eq_left d,timeValue,mul_assoc] using moving_one e p z u v
  | succ n ih =>
    have k (b : Bool) := ih (axis b a::v) (by
      rw [List.cons_append,total_cons,axis_grade]
      rw [Nat.cast_succ,add_mul,one_mul] at d
      omega)
    have j := ((k false).add (k true)).const_mul s.2⁻¹
    simp only [List.cons_append] at j
    simp only [phase_step]
    have f : s.2⁻¹ * (pureValue x y s b
          (fun t => chargeRead G t * (ratio s.2 t ^ n * Moment.mono (axis false a::(v ++ w)) t)) +
        pureValue x y s b
          (fun t => chargeRead G t * (ratio s.2 t ^ n * Moment.mono (axis true a::(v ++ w)) t))) =
        pureValue x y s b (fun t => chargeRead G t * (ratio s.2 t ^ (n+1) * Moment.mono (v ++ w) t)) := by
      cases b <;> simp only [pureValue,Bool.false_eq_true,↓reduceIte,symmTest,mono_cons,
        pow_succ,ratio,symbol_side,pick] <;> ring
    rw [f] at j
    exact j

end Port
end HH
