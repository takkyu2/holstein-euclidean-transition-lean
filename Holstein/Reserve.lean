module

public import Holstein.TransferFlux

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

theorem compress_time (E : I → ℝ) (Q : COp I) (q : Slots I) (d : Bounded q)
    (p : UnitBound P) (a : UnitBound A) (hu : 0 ≤ u) {C : ℝ}
    (f : ∀ U V : COp I, UnitBound U → UnitBound V →
      ‖trace (U * ray E (u+duration q:ℝ) * V * Q)‖ ≤ C) :
    ‖trace (P * ray E u * A * product E q * Q)‖ ≤ C := by
  induction q generalizing P A u with
  | nil => simpa [product,duration] using f _ _ p a
  | cons z q ih =>
    rcases z with ⟨t,B⟩
    obtain ⟨ht,b⟩ := d (t,B) (by simp)
    have hd : Bounded q := fun x hx => d x (List.mem_cons_of_mem _ hx)
    rw [show product E ((t,B)::q) = ray E t * B * product E q from by
      simp only [product,List.map_cons,List.prod_cons],
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (product E q) Q]
    refine Word.transfer E p a b hu ht ?_
    intro U V hU hV
    rw [← Matrix.mul_assoc]
    exact ih hd hU hV (add_nonneg hu ht) (fun i j a b => by
      simpa only [duration,List.map_cons,List.sum_cons,add_assoc] using f i j a b)

theorem transport_half {m : ℝ} (hm : 0 ≤ m) (w : Small E A m) (a : UnitBound A)
    (p : UnitBound P) (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (q : Slots I) (d : Bounded q) (s : u + duration q = 1) :
    ‖trace (flux E A u * P * product E q)‖ ≤ exp (-(m*u)) * (2 * traceZ E 1) := by
  rw [Matrix.mul_assoc,trace_mul_comm]
  have h := compress_time E (flux E A u) q d unit_id p (le_refl (0:ℝ))
    (C:=exp (-(m*u)) * (2 * traceZ E 1))
  have k : ray E 0 = 1 := by simp [ray,diagonal_one]
  rw [Complex.ofReal_zero,k,one_mul,one_mul] at h
  apply h
  intro U V x y
  rw [zero_add,trace_mul_comm,show duration q = 1-u by linarith,
    Complex.ofReal_sub,Complex.ofReal_one]
  simpa only [relay,Matrix.mul_assoc] using small_relay hm w a x y hu hu'

theorem two_pieces (E : I → ℝ) (A : COp I) (u : ℝ) :
    flux E A u = ray E (u/2:ℝ) * flux E A (u/2:ℝ) +
      flux E A (u/2:ℝ) * ray E (u/2:ℝ) := by
  have g : ray E (u/2:ℝ) * ray E (u/2:ℝ) = ray E u := by
    rw [← ray_add,← Complex.ofReal_add,add_halves]
  unfold flux
  rw [mul_sub,sub_mul,← Matrix.mul_assoc _ _ A,g,Matrix.mul_assoc A,g,Matrix.mul_assoc]
  abel

omit [DecidableEq I] in
theorem duration_nn (q : Slots I) (d : Bounded q) : 0 ≤ duration q := by
  apply List.sum_nonneg
  intro u h
  obtain ⟨x,p,rfl⟩ := List.mem_map.mp h
  exact (d x p).1

end Transport
end HH
