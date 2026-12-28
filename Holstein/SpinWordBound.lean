module

public import Holstein.SourceLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {I : Type} [Fintype I] [DecidableEq I] {A U : Op I}

def eigenSlot (U : Op I) (p : ℝ × Op I) : ℝ × COp I :=
  (p.1,present U (complexify p.2))

def realWord (A : Op I) (l : List (ℝ × Op I)) :=
  (l.map fun x => kernel A x.1 * x.2).prod

theorem toEigen (a : Aᵀ = A) (u : Resolves A U) (q : List (ℝ × Op I)) :
    present U (complexify (realWord A q)) =
      product (levels A U) (q.map (eigenSlot U)) := by
  induction q with
  | nil => simp [realWord,product,cIdentity,present_id u.1]
  | cons x q ih =>
    rw [show realWord A (x::q) = kernel A x.1 * x.2 * realWord A q by simp [realWord],cMul,
      present_mul u.1,ih,cMul,present_mul u.1,present_kernel a u]
    simp only [product,List.map_cons,List.prod_cons,eigenSlot]

theorem real_holder (a : Aᵀ = A) (u : Resolves A U) (B : Op I) (b : ℝ)
    (hb : 0 ≤ b) (g : Bnd B 1) (q : List (ℝ × Op I))
    (h : ∀ x ∈ q, 0 ≤ x.1 ∧ Bnd x.2 1) :
    |trace (kernel A b * B * realWord A q)| ≤ Z A U (b+(q.map Prod.fst).sum) := by
  have m : Bounded (q.map (eigenSlot U)) := by
    intro x hx
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp hx
    exact ⟨(h p k).1,present_unit u.1 (qualify (h p k).2)⟩
  have r := holder (levels A U) b hb (present_unit u.1 (qualify g)) _ m
  have e : duration (q.map (eigenSlot U)) = (q.map Prod.fst).sum := by
    simp [duration,Function.comp_def,eigenSlot]
  rw [e,← toEigen a u,← present_kernel a u,← present_mul u.1,← present_mul u.1,
    present_trace u.1,← cMul,← cMul,cTrace,Complex.norm_real,Real.norm_eq_abs] at r
  exact r

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

def durationSpin (b : ℝ) (l : List (Visit X)) := b + (l.map Visit.dt).sum

theorem uniform (w : Edge X → ℝ) (h : ℝ) (B : Op (Spins X)) (g : Bnd B 1)
    (b : ℝ) (hb : 0 ≤ b) {l : List (Visit X)} (s : ∀ z ∈ l, Visit.valid z) :
    |observable w h B b l| ≤
      Z (Flow.spin w h) (frame (Flow.spin w h)) (durationSpin b l) := by
  let f (z : Visit X) := (z.dt,spinUnit z.x z.y z.s z.r z.u z.v)
  have e : ∀ x ∈ l.map f, 0 ≤ x.1 ∧ Bnd x.2 1 := by
    intro x hx
    obtain ⟨z,r,rfl⟩ := List.mem_map.mp hx
    exact ⟨(s z r).1.le,spinUnit_bound z⟩
  rw [observable,abs_mul,abs_of_pos (weights_bound s).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weights_bound s).2).trans ?_
  have a := real_holder (spin_sym w h) (complete (spin_sym w h)) B b hb g (l.map f) e
  simp only [realWord,List.map_map] at a
  exact a

end EndTrace
end HH
