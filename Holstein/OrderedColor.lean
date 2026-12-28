module

public import Holstein.Tape

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}

def eventMean (m : ℕ) (h c : ℝ) (B : TestOp m) (z : Tape k) :=
  let β := scaleB m c
  (exp (totalOdd z/8):ℂ) * blended (field m h) (endTime β z) B (scaleTime β z)

def fixed (m : ℕ) (c h R : ℝ) (a : Color) (z : Tape k) (x : Fin k → Fin m) :=
  value (field m h) (endTime (scaleB m c) z) R a (scaleTime (scaleB m c) z) x

theorem fixed_mean (m : ℕ) (c h R : ℝ) (a : Color) (z : Tape k) :
    univ.expect (fixed m c h R a z) = eventMean m h c (insertColor (Fin m) R a) z := by
  rw [eventMean,← average_formula,mul_expect]
  exact expect_congr rfl fun x _ => by rw [fixed,value,reply,lag_schedule];rfl

theorem row_matched (m : ℕ) (h β : ℝ) (d : Matches z) (j : Fin k) :
    univ.expect (row m h (scaleTime β z j)) =
      kernel (completeCell (Fin m) h) (β*(z j).dt) * op (Fin m) (letterOf (z j)) := by
  rw [mean_insertion]
  congr 1
  simp only [scaleTime,spinUnit,(d j).1,(d j).2,and_self,↓reduceIte,
    op,letterOf,group_expect]

theorem matches_evolve (m : ℕ) (h c : ℝ) (d : Matches z) :
    (List.ofFn (fun j => univ.expect (row m (field m h) (scaleTime (scaleB m c) z j)))).prod =
      evolve (cell (Fin m) h) (spinBeta (Fin m) c) (agenda (Fin m) (spell z)) := by
  simp only [row_matched m _ _ d,evolve,agenda,spell,List.map_ofFn,Function.comp_def]
  rfl

theorem mean_clock (m : ℕ) (h c : ℝ) (B : TestOp m) (d : Matches z) :
    eventMean m h c B z = ((weight z * chrono c h B (spell z) : ℝ) : ℂ) := by
  rw [eventMean,blended,T5.duration,matches_evolve _ _ _ d,← Complex.ofReal_mul,
    chrono,weight,← mul_div_assoc,← mul_div_assoc,← mul_assoc]
  rfl

theorem failed {z : Tape k} (u : ¬Matches z) (m : ℕ) (c h R : ℝ) (a : Color)
    (x : Fin k → Fin m) : fixed m c h R a z x = 0 := by
  unfold Matches at u
  push Not at u
  obtain ⟨j,t⟩ := u
  rw [fixed,value]
  refine disconnected _ _ _ (r:=specify (scaleTime (scaleB m c) z j) (x j))
    (List.mem_ofFn.mpr ⟨j,rfl⟩) ?_
  by_cases b : (z j).x.1 = (z j).y.1
  · exact Or.inr (t b).symm
  exact Or.inl fun k => b (congrArg (@Prod.fst Bool (Fin m)) k)

theorem fixed_symm (m : ℕ) (c h R : ℝ) (a : Color) (z : Tape k) :
    Mark.Symmetric (fixed m c h R a z) := stable m _ _ _ _ _

theorem fixed_cap (m : ℕ) [NeZero m] (hc : 0 < c) (h : ℝ) (r : 1/3 < R)
    (a : Color) (u : Fits z) (x : Fin k → Fin m) :
    ‖fixed m c h R a z x‖ ≤ 6^k :=
  stable_bound _ (u.after (scaleB_pos m hc)).le r a (u.scaled (scaleB_pos m hc)) x

end T5
end HH
