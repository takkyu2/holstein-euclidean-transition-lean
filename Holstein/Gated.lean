module

public import Holstein.CellWord

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}
variable {w : Edge X → ℝ} {D₀ h b a β C : ℝ} {z : List (Visit X)}

open scoped Classical

def rawHH (t h β b a : ℝ) (B : Op (Infinity X)) (z : List (Visit X)) :=
  result (fun _ => 1) t h (fullList B b a z) /
    (partition (fun _ : Edge X => 1) t (t^2*h) (β/t^2):ℂ)
def gated (t h β b a : ℝ) (B : Op (Infinity X)) (z : List (Visit X)) :=
  if OpenAt t b a z then (exp (delaysOdd z / 8):ℂ) * rawHH t h β b a B z else 0

variable [Nonempty X]

theorem source_gate (h : ℝ) (B : Op (Infinity X)) (p : 0 < C)
    (g : ∀ k, Bnd (sectionOp B k) C) (s : ∀ y ∈ z, Visit.valid y)
    (hb : 0 < b) (ha : 0 ≤ a) (hβ : 0 < β) (u : durationSpin b z = β) :
    Tendsto (fun t => gated t h β b a B z) (𝓝[>] 0)
      (𝓝 ((exp (delaysOdd z / 8):ℂ) * normObservable h b (source B) z)) := by
  have e := (bounded_source (complete_budget X) h B p g s hb ha hβ).2
  rw [normObservable,u,Complex.ofReal_div,completeCell]
  refine (e.const_mul (exp (delaysOdd z / 8):ℂ)).congr' ?_
  filter_upwards [open_times s hb a] with t ht
  rw [gated,ite_eq_left ht];rfl

theorem source_open {t : ℝ} (h : ℝ) (B : Op (Infinity X)) (p : 0 < C)
    (g : ∀ k, Bnd (sectionOp B k) C) (o : OpenAt t b a z) :
    rawHH t h β b a B z = (C:ℂ) * rawHH t h β b a (C⁻¹ • B) z := by
  let U := C⁻¹ • B
  have m := good_times o U (fun k => qualify_scaled p (g k))
  have r := convergence (complete_budget X) t (t^2*h) m (by simp [fullList])
  have e : C • U = B := smul_inv_smul₀ p.ne' B
  have j := ((r.const_mul (C:ℂ)).congr (fun k =>
    (smul_cut (fun _ => 1) t (t^2*h) C U k b a (visits z)).symm)).limUnder_eq
  rw [e] at j
  rw [rawHH,rawHH,show result (fun _ => 1) t h (fullList B b a z) = _ from j,mul_div_assoc]
  rfl

theorem gate_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (h : ℝ)
    (hβ : 0 < β) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ B : Op (Infinity X), ∀ C, 0 < C →
      (∀ k, Bnd (sectionOp B k) C) → ∀ b a : ℝ, ∀ z : List (Visit X),
      durationSpin b z = β → a + delays z = delaysOdd z → ‖gated t h β b a B z‖ ≤ 2*C := by
  filter_upwards [full_T2 (complete_budget X) h hβ,(cold hβ).eventually
    (eventually_ge_atTop 1)] with t T v B C p g b a z u d
  rw [gated]
  split
  · next o =>
      let U := C⁻¹ • B
      have w := good_times o U (fun k => qualify_scaled p (g k))
      obtain ⟨l,f⟩ := length_word t b a U z d
      rw [u] at l
      have j := (T _ w l).2
      rw [f,neg_div] at j
      have k : ‖rawHH t h β b a U z‖ ≤ 2 * exp (-(delaysOdd z/8)) := by
        rw [rawHH,norm_div,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (partition_pos (complete_budget X) _ _ v)]
        exact j
      rw [source_open h B p g o,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (exp_pos _),Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k p.le)
        (exp_pos _).le).trans_eq ?_
      rw [exp_neg];have := exp_pos (delaysOdd z/8);field_simp
  rw [norm_zero];positivity

end Phase
end HH
