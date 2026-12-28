module

public import Holstein.PortPower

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


theorem selected (e : Meeting c H x y s) (p : Center c H r h) (z : Along l m q w)
    (u : MaskLimit l g G) (a : Color) :
    Tendsto (fun i => chrono c (h (m i)) (readOp (Fin (m i)) (g i) *
      Phase.axialTerm (Fin (m i)) (wc x y) s.2 a (-Moment.total w)) (q i)) l
      (𝓝 (colorWeight x y s r G a * Moment.mono w (Phase.tip x y s a))) := by
  by_cases o : Moment.total w = 0
  · have k := moving_time e p z (u.cut (wc x y) a) []
    have j : Phase.mix x y s (massAt r 0) (test (fun p => G p * linearMask (wc x y) a p) w) =
        colorWeight x y s r G a * Moment.mono w (Phase.tip x y s a) := by
      have i (b : Color) : test (fun p => G p * linearMask (wc x y) a p) w (Phase.tip x y s b) =
          chargeRead G (Phase.tip x y s b) * (if a = b then 1 else 0) * Moment.mono w (Phase.tip x y s b) := by
        rw [← linear_test s e.gap,test,classical,ite_eq_left o];rfl
      unfold Phase.mix
      rw [show poleP x y = Phase.tip x y s cp from rfl,show poleM x y = Phase.tip x y s cm from rfl,
        show plane s = Phase.tip x y s sc from rfl,i,i,i]
      cases a <;> simp only [colorWeight,↓reduceIte,reduceCtorEq,mul_zero,mul_one,add_zero,
        zero_add,zero_mul,mul_assoc]
    rw [List.nil_append,j] at k
    simpa only [timeValue,eval,List.map_nil,List.prod_nil,mul_one,Phase.axialTerm,o,neg_zero,
      ↓reduceIte,readOp,diagonal_mul_diagonal] using k
  have y' : Moment.mono w (poleM x y) = 0 := pole_support y x _ o
  have d := neg_ne_zero.mpr o
  cases a with
  | cp => simp [Phase.axialTerm,d,Phase.tip,pole_support x y _ o,chrono];exact tendsto_const_nhds
  | cm => simp [Phase.axialTerm,d,Phase.tip,y',chrono];exact tendsto_const_nhds
  | sc =>
    have b := rotating e p z u (decide (0 < -Moment.total w)) (-Moment.total w).natAbs []
      (by rw [band_degree,List.nil_append,neg_add_cancel])
    have j : ratio s.2 (plane s) = 1 := by
      simp only [ratio,plane,add_halves,inv_mul_cancel₀ (by linarith [e.r_bound] : s.2 ≠ 0)]
    simpa only [eval,List.map_nil,List.prod_nil,mul_one,List.nil_append,Phase.mix,y',j,
      pole_support x y _ o,one_pow,mul_zero,zero_add,one_mul,Phase.axialTerm,ite_eq_right d,
      ↓reduceIte,Phase.band,Phase.tip] using b

end Port
end HH
