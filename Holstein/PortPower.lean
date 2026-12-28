module

public import Holstein.PortTime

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


def colorWeight (x y : ℝ) (s : Cell.Spin) (r : ℝ) (G : Cell.Spin → ℝ) (a : Color) :=
  massAt r 0 a * chargeRead G (Phase.tip x y s a)

theorem phase_step (X : Type) [Fintype X] [DecidableEq X] (c h R : ℝ) (a : Bool) (n : ℕ)
    (v : Text) (q : Visits) (M : Op (Spins X)) :
    chrono c h (M * (Phase.rotate X R a ^ (n+1) * eval X v)) q =
    R⁻¹ * (chrono c h (M * (Phase.rotate X R a ^ n * eval X (axis false a::v))) q +
      chrono c h (M * (Phase.rotate X R a ^ n * eval X (axis true a::v))) q) := by
  rw [pow_succ,Matrix.mul_assoc,eval_cons,eval_cons]
  have e : Phase.rotate X R a * eval X v =
      R⁻¹ • (op X (axis false a) * eval X v + op X (axis true a) * eval X v) := by
    rw [Phase.rotate,smul_mul_assoc,add_mul]
  rw [e,mul_smul_comm,mul_add,mul_smul_comm,mul_add,chrono_smul,chrono_add]

theorem rotating (e : Meeting c H x y s) (p : Center c H r h) (z : Along l m q w)
    (u : MaskLimit l g G) (a : Bool) (n : ℕ) (v : Text)
    (d : (n:ℤ) * Phase.step a + Moment.total (v ++ w) = 0) :
    Tendsto (fun i => chrono c (h (m i)) (readOp (Fin (m i)) (g i) *
      (Phase.rotate (Fin (m i)) s.2 a ^ n * eval (Fin (m i)) v)) (q i)) l
      (𝓝 (Phase.mix x y s (colorWeight x y s r G)
        (fun t => ratio s.2 t ^ n * Moment.mono (v ++ w) t))) := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add] at d
    simpa only [pow_zero,one_mul,Phase.mix,colorWeight,Phase.tip,test,classical,
      ite_eq_left d,timeValue,mul_assoc] using moving_time e p z u v
  | succ n ih =>
    have k (b : Bool) := ih (axis b a::v) (by
      rw [List.cons_append,total_cons,axis_grade]
      rw [Nat.cast_succ,add_mul,one_mul] at d
      omega)
    have j := ((k false).add (k true)).const_mul s.2⁻¹
    simp only [List.cons_append,split_ratio] at j
    simp only [phase_step]
    exact j

end Port
end HH
