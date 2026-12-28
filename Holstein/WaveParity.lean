module

public import Holstein.WaveDrift

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

def Twin (U V : E → ℝ) := ∀ x, U (-x) = V x

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem Twin.reverse (h : Twin U V) : Twin V U := fun x => by rw [← h,neg_neg]

omit [FiniteDimensional ℝ E] in
theorem Twin.drift_of (h : Twin U V) (k : ℝ) (v w : E) :
    Twin (drift k (-v) (-w) U) (drift k v w V) := by
  intro x
  simp only [drift,← neg_add,h (x+v),inner_neg_left,inner_neg_right,neg_neg,base,norm_neg]

omit [FiniteDimensional ℝ E] in
theorem Twin.reduce_of (h : Twin U V) (l : List E) : Twin (reduce l U) (reduce l V) := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    intro x
    have r (s : ℝ) : line (reduce l U) (-x) v s = line (reduce l V) x v (-s) := by
      rw [line,line,← ih,neg_add,neg_smul,neg_neg]
    simp only [reduce,Sweep,free,mass,boltz,r]
    rw [integral_neg_eq_self (fun s : ℝ => exp (-line (reduce l V) x v s))]

theorem Twin.restore_of (h : Twin U V) (l : List E) (k : ℝ) :
    Twin (restore l k U) (restore l k V) := by
  intro x
  simp only [restore,fill,h.reduce_of l x,map_neg,norm_neg]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem Twin.both (h : Twin U V) : Twin (unite (fun b : Bool => cond b U V))
    (unite (fun b : Bool => cond b U V)) := by
  intro x
  simp only [unite,total,Fintype.sum_bool,Bool.cond_true,Bool.cond_false,h x,h.reverse x]
  rw [add_comm]

end Wave
end HH
