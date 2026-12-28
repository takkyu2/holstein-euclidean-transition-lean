module

public import Holstein.OneList

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {A B : Ω → COp I} {r : Ω → ℝ} {K : ℕ}

def Entries (A : Ω → COp I) := ∀ i j, Measurable fun t => A t i j

omit [Fintype I] [DecidableEq I] in
theorem constant (M : COp I) : Entries (fun _ : Ω => M) := fun _ _ => measurable_const

omit [Fintype I] [DecidableEq I] in
theorem discrete {D : Type} [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {d : Ω → D} (w : Measurable d) (M : D → COp I) : Entries (fun x => M (d x)) :=
  fun i j => (measurable_of_countable (fun a => M a i j)).comp w

omit [DecidableEq I] in
theorem Entries.mul (a : Entries A) (b : Entries B) : Entries (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (a i k).mul (b k j)

omit [DecidableEq I] in
theorem Entries.trace (a : Entries A) : Measurable (fun x => Matrix.trace (A x)) :=
  Finset.measurable_sum _ fun i _ => a i i

theorem entries_prod {k : ℕ} (f : Fin k → Ω → COp I) (a : ∀ j, Entries (f j)) :
    Entries (fun x => (List.ofFn fun j => f j x).prod) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact constant _
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (a 0).mul (ih (fun j => f j.succ) fun j => a _)

theorem entries_kernel (M : Op I) (v : Measurable r) :
    Entries (fun x => complexify (kernel M (r x))) := by
  intro i j
  suffices Measurable (fun x => kernel M (r x) i j) from Complex.measurable_ofReal.comp this
  simp only [kernel,Heat.root,Heat.mix,of_apply,Heat.weight]
  apply Finset.measurable_sum
  intro k _
  fun_prop

theorem entries_event {w : Edge X → ℝ} {t μ : ℝ} {e : Ω → Event X} {s : Bool}
    (a : Measurable (fun x => (e x).1)) (b : ∀ x, (e x).2.1 = s)
    (f : Entries (fun x => (e x).2.2)) (K : ℕ) :
    Entries (fun x => letter w t μ K (e x)) := by
  simp only [letter,insertion,localOp,slice,b]
  refine (entries_kernel _ a).mul ((constant _).mul ?_)
  exact fun i j => f (number i) (number j)

end T5
end HH
