module

public import Holstein.PureTips

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Solo

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase

variable {c H x y r U k : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}
    {g : Cell.Spin → ℝ} {w : Text} {a : Bool}


theorem pure_observe (e : Pure c k x y s a) (b : 0 < c) (t : Tendsto h atTop (𝓝 k))
    {g : Point → ℝ} (u : Continuous g) :
    Tendsto (fun n => observe (Fin n) c (h n) g) atTop (𝓝 (pureValue x y s a g)) := by
  have z : Continuous (symmTest g) := (u.add (u.comp continuous_swap)).const_mul _
  have q (A B) (j : Cell.Minimizes Δ c k A B) : symmTest g (A,B) = pureValue x y s a g := by
    have y := e A B j
    cases a
    · rcases (show _ ∨ _ from y) with r|r
      · rw [r];rfl
      rw [r,pureValue,ite_eq_right Bool.false_ne_true]
      simp only [symmTest,poleP,poleM,Prod.swap_prod_mk]
      ring
    rw [show (A,B) = plane s from y]
    simp only [symmTest,plane,Prod.swap_prod_mk,pureValue,ite_true]
    ring
  simpa only [symm_avg] using pin b t z q

theorem pure_word (e : Pure c k x y s a) (b : 1000000 ≤ c) (p : k ∈ Set.Icc 0 (Δ-1/32))
    (t : Tendsto h atTop (𝓝 k)) (u : Continuous g) (d : Masked g) (w : Text) :
    Tendsto (fun n => wordValue (Fin n) c (h n) g w)
      atTop (𝓝 (pureValue x y s a (test g w))) := by
  have q := (word_approx (classified b p) t u d w).add
    (pure_observe e (by linarith) t (test_cont u w))
  simpa only [sub_add_cancel,zero_add] using q

end Solo
end HH
