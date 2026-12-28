module

public import Holstein.Reserve

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

omit [Fintype I] in
theorem ray_zero (E : I → ℝ) : ray E 0 = 1 := by simp [ray,diagonal_one]

omit [DecidableEq I] in
theorem slot_prepend (q : Slots I) (d : Bounded q) (hu : 0 ≤ u) (a : UnitBound A) :
    Bounded ((u,A)::q) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ⟨hu,a⟩
  exact d _ h

omit [DecidableEq I] in
theorem slot_append (q : Slots I) (d : Bounded q) (hu : 0 ≤ u) (a : UnitBound A) :
    Bounded (q ++ [(u,A)]) := by
  intro x hx
  rcases List.mem_append.mp hx with h|k
  · exact d _ h
  rw [List.mem_singleton] at k
  subst x;exact ⟨hu,a⟩

def error (m u : ℝ) := 4 * exp (-(m*(u/2)))

theorem slide {m : ℝ} (hm : 0 ≤ m) (w : Small E A m) (a : UnitBound A)
    (p : UnitBound P) (hu : 0 ≤ u)
    (q : Slots I) (d : Bounded q) (s : u + duration q = 1) :
    ‖trace (flux E A u * P * product E q)‖ ≤ error m u * traceZ E 1 := by
  have l : 0 ≤ u/2 := by linarith
  have b : u/2 ≤ 1/2 := by linarith [duration_nn q d]
  have h := transport_half hm w a p l b _ (slot_append q d l unit_id)
    (by simp only [duration,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton]; unfold duration at s; linarith)
  have k := transport_half hm w a unit_id l b _ (slot_prepend q d l p)
    (by simp only [duration,List.map_cons,List.sum_cons]; unfold duration at s; linarith)
  simp only [product,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
    Matrix.mul_one,← Matrix.mul_assoc] at h
  simp only [product,List.map_cons,List.prod_cons,Matrix.mul_one,← Matrix.mul_assoc] at k
  rw [two_pieces,add_mul,add_mul,trace_add]
  apply (norm_add_le ..).trans
  rw [show ray E (u/2:ℝ) * flux E A (u/2:ℝ) * P * product E q =
      ray E (u/2:ℝ) * (flux E A (u/2:ℝ) * P * product E q) by simp only [Matrix.mul_assoc],
    trace_mul_comm (ray E (u/2:ℝ))]
  exact (add_le_add h k).trans_eq (by unfold error;ring)

end Transport
end HH
