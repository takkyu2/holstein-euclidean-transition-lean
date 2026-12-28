module

public import Holstein.SlideList

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

variable {m ρ : ℝ} {q l r : Slots I}

def park (q : Slots I) := q.map (fun x => ((0:ℝ),x.2))

omit [DecidableEq I] in
theorem clean_park (d : Clean E m q) : Clean E m (park q) := by
  intro x hx
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp hx
  exact ⟨le_rfl,(d _ b).2⟩

omit [Fintype I] [DecidableEq I] in
theorem park_duration (q : Slots I) : duration (park q) = 0 := by
  induction q with
  | nil => simp [duration,park]
  | cons x q ih =>
    rw [show park (x::q) = (0,x.2)::park q from rfl,duration_cons,ih,add_zero]

theorem park_pieces (q : Slots I) : pieces (park q) = pieces q := by
  simp [pieces,park,Function.comp_def]

theorem park_product (E : I → ℝ) (q : Slots I) : product E (park q) = pieces q := by
  simp [product,pieces,park,Function.comp_def,ray_zero]

theorem cyc_move (hm : 0 ≤ m) (k : ρ ≤ 1) (d : Clean E m q) (p : UnitBound P) :
    ‖trace (ray E 1 * (pieces q * P)) - trace (ray E 1 * (P * pieces q))‖ ≤
      charge E m ρ q.length := by
  have h := accumulate hm (clean_park d) p (show (0:ℝ) ≤ 1 from zero_le_one)
    (by rw [park_duration,add_zero]) (ρ:=ρ) (fun x t e =>
      k.trans (le_add_of_nonneg_right
        ((clean_park d) x (by rw [e];exact List.mem_cons_self ..)).1))
  rw [park_pieces,park_product,Complex.ofReal_one,Matrix.mul_assoc _ (pieces q)] at h
  simpa only [park,List.length_map] using h

theorem start_here (hm : 0 ≤ m) (d : Clean E m q) (s : duration q = 1)
    (f : ∀ x t, q = x::t → ρ ≤ x.1) :
    ‖trace (product E q) - trace (ray E 1 * pieces q)‖ ≤ charge E m ρ q.length := by
  have h := accumulate hm d unit_id (le_refl 0) (by rw [zero_add,s])
    (ρ:=ρ) (fun x t e => by rw [zero_add];exact f x t e)
  simpa only [Complex.ofReal_zero,ray_zero,Matrix.one_mul,Matrix.mul_one] using h

omit [Fintype I] [DecidableEq I] in
theorem duration_append (l r : Slots I) : duration (l++r) = duration l + duration r := by
  simp [duration]

theorem pieces_append (l r : Slots I) : pieces (l++r) = pieces l * pieces r := by simp [pieces]

theorem product_append (E : I → ℝ) (l r : Slots I) :
    product E (l++r) = product E l * product E r := by simp [product]

theorem start_any (hm : 0 ≤ m) (k : ρ ≤ 1) (d : Clean E m (l++r))
    (s : duration (l++r) = 1) (f : ∀ x t, r++l = x::t → ρ ≤ x.1) :
    ‖trace (product E (l++r)) - trace (ray E 1 * pieces (l++r))‖ ≤
      2 * charge E m ρ (l++r).length := by
  have j : Clean E m (r++l) := by
    intro x h
    exact d x (by rw [List.mem_append,or_comm,← List.mem_append];exact h)
  have a : Clean E m l := fun _ h => d _ (List.mem_append_left r h)
  have b : Bounded r := fun _ h => d.safe _ (List.mem_append_right l h)
  have g := start_here hm j (by rw [duration_append,add_comm,← duration_append,s]) f
  have v := cyc_move hm k a (Bounded.pieces_bound b)
  rw [product_append,trace_mul_comm,← product_append,pieces_append]
  rw [pieces_append,List.length_append,add_comm,← List.length_append] at g
  have h := (norm_sub_le_norm_sub_add_norm_sub (trace (product E (r++l)))
    (trace (ray E 1 * (pieces r * pieces l))) (trace (ray E 1 * (pieces l * pieces r)))).trans
    (add_le_add g (by rw [norm_sub_rev];exact v : _ ≤ charge E m ρ l.length))
  apply h.trans
  rw [two_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by simp : l.length ≤ (l++r).length))
    (mul_nonneg (by unfold error;positivity) (traceZ_nn ..)))

end Transport
end HH
