module

public import Holstein.Slide

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

def pieces (q : Slots I) : COp I := (q.map Prod.snd).prod
def Clean (E : I → ℝ) (m : ℝ) (q : Slots I) :=
  ∀ x ∈ q, 0 ≤ x.1 ∧ UnitBound x.2 ∧ Small E x.2 m

variable {m ρ : ℝ} {q : Slots I}

omit [DecidableEq I] in
theorem Clean.safe (s : Clean E m q) : Bounded q :=
  fun _ i => ⟨(s _ i).1,(s _ i).2.1⟩

theorem Bounded.pieces_bound (h : Bounded q) : UnitBound (pieces q) := by
  induction q with
  | nil => exact unit_id
  | cons x q ih =>
    rw [pieces,List.map_cons,List.prod_cons,← pieces]
    exact (h _ (List.mem_cons_self ..)).2.mul (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

theorem slide_right (hm : 0 ≤ m) (w : Small E A m) (a : UnitBound A)
    (p : UnitBound P) (hu : 0 ≤ u) (d : Bounded q) (s : u + duration q = 1) :
    ‖trace (ray E u * A * product E q * P) -
      trace (ray E u * product E q * (P*A))‖ ≤ error m u * traceZ E 1 := by
  have b := slide hm w a unit_id hu _ (slot_append q d le_rfl p)
    (by simpa only [duration,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,add_zero] using s)
  rw [Matrix.mul_one,show product E (q ++ [(0,P)]) = product E q * P by
    simp [product,ray_zero],flux,sub_mul,trace_sub,Matrix.mul_assoc A,
    trace_mul_comm A] at b
  simpa only [Matrix.mul_assoc] using b

theorem error_le (hm : 0 ≤ m) (h : ρ ≤ u) : error m u ≤ error m ρ :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (by linarith : ρ/2 ≤ u/2) hm))) (by norm_num)

theorem pieces_cons (x : ℝ × COp I) (q : Slots I) :
    pieces (x :: q) = x.2 * pieces q := by simp [pieces]

theorem product_cons (x : ℝ × COp I) (q : Slots I) :
    product E (x :: q) = ray E x.1 * x.2 * product E q := by simp [product]

omit [Fintype I] [DecidableEq I] in
theorem duration_cons (x : ℝ × COp I) (q : Slots I) :
    duration (x :: q) = x.1 + duration q := by simp [duration]

def charge (E : I → ℝ) (m ρ : ℝ) (n : ℕ) := n * (error m ρ * traceZ E 1)

theorem accumulate (hm : 0 ≤ m) (d : Clean E m q) (p : UnitBound P)
    (hu : 0 ≤ u) (s : u + duration q = 1) (hi : ∀ x t, q = x::t → ρ ≤ u + x.1) :
    ‖trace (ray E u * product E q * P) - trace (ray E 1 * (P * pieces q))‖ ≤
      charge E m ρ q.length := by
  induction q generalizing P u with
  | nil =>
    simp [duration] at s
    simp [s,product,pieces,charge]
  | cons x q ih =>
    obtain ⟨t,a,w⟩ := d _ (List.mem_cons_self ..)
    have b : Clean E m q := fun _ h => d _ (List.mem_cons_of_mem _ h)
    have v := add_nonneg hu t
    have f : u+x.1+duration q = 1 := by rw [duration_cons] at s;linarith
    have l := hi _ _ rfl
    have g := slide_right hm w a p v b.safe f
    have k := ih b (p.mul a) v f (by
      rintro y tail rfl
      exact l.trans (le_add_of_nonneg_right (b y (List.mem_cons_self ..)).1))
    rw [product_cons,← Matrix.mul_assoc,← Matrix.mul_assoc,← ray_add,← Complex.ofReal_add,
      pieces_cons,← Matrix.mul_assoc P]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (trace (ray E (u+x.1:ℝ) * product E q * (P*x.2))) _).trans ?_
    refine (add_le_add (g.trans (mul_le_mul_of_nonneg_right (error_le hm l)
      (traceZ_nn ..))) k).trans_eq ?_
    simp only [charge,List.length_cons,Nat.cast_add,Nat.cast_one];ring

end Transport
end HH
