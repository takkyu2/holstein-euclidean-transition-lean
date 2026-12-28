module

public import Holstein.PortTag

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
variable {ρ₀ : Option Bool}

theorem test_def (o : Moment.total w = 0) (g : Cell.Spin → ℝ) :
    test g w = fun p => chargeRead g p * Moment.mono w p := by
  funext p; rw [test,classical,ite_eq_left o]


def credit (D : Book ρ₀) (G : Cell.Spin → ℝ) (a : Color) :=
  massAtPeak D a * chargeRead G (peak D a)

theorem chosen (D : Book ρ₀) (z : Along l m q w) (u : MaskLimit l g G) (a : Color) :
    Tendsto (fun i => chrono D.c (D.h (m i)) (readOp (Fin (m i)) (g i) *
      act ρ₀ (Fin (m i)) (wc D.x D.y) D.s.2 a (-Moment.total w)) (q i)) l
      (𝓝 (credit D G a * Moment.mono w (peak D a))) := by
  cases ρ₀ with
  | none => exact selected D.meet D.center z u a
  | some b =>
    have e : Single b D.c D.H D.x D.y D.s := D.meet
    have p : Pinned b D.c D.H D.x D.y D.s D.h := D.center
    by_cases o : Moment.total w = 0
    · have k := moving_one e p z (u.tint (wc D.x D.y) a) []
      rw [List.nil_append,test_def o,singles e.gap] at k
      simpa only [timeValue,eval,List.map_nil,List.prod_nil,mul_one,act,singleTerm,o,neg_zero,
        ↓reduceIte,readOp,diagonal_mul_diagonal,credit,massAtPeak,portion,peak] using k
    have f := rotate_one e p z u (decide (0 < -Moment.total w)) (-Moment.total w).natAbs []
      (by rw [band_degree,List.nil_append,neg_add_cancel])
    have j : ratio D.s.2 (plane D.s) = 1 := by
      simp only [ratio,plane,add_halves,inv_mul_cancel₀ (by linarith [e.r_bound] : D.s.2 ≠ 0)]
    have k := f.const_mul (1/4:ℝ)
    have i := pole_support D.x D.y w o
    have m : Moment.mono w (poleM D.x D.y) = 0 := pole_support D.y D.x w o
    have f' : (poleP D.x D.y).swap = poleM D.x D.y := rfl
    cases b <;> cases a <;>
      simpa only [eval,List.map_nil,List.prod_nil,mul_one,List.nil_append,pureValue,symmTest,f',
        i,m,j,one_pow,mul_zero,zero_add,one_mul,act,singleTerm,ite_eq_right (neg_ne_zero.mpr o),
        Phase.band,credit,peak,portion,massAtPeak,face,Bool.false_eq_true,↓reduceIte,reduceCtorEq,
        Phase.tip,mul_smul_comm,chrono_smul,mul_assoc] using k

end Port
end HH
