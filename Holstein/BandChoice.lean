module

public import Holstein.Selectors

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}
variable {k l : ℤ} {u R : ℝ}

open Color

theorem unit_power {I : Type} [Fintype I] [DecidableEq I] {D : Op I} {r : ℝ}
    (b : Bnd D r) (n : ℕ) : Bnd (D^n) (r^n) := by
  induction n with
  | zero => simp only [pow_zero];exact Bnd.one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul b

theorem rotate_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (r : 1/3 < R) (a : Bool) : Bnd (rotate X R a) 6 := by
  have p : 0 < R := by linarith
  refine (((op_bound X (axis false a)).add (op_bound X (axis true a))).smul R⁻¹).mono ?_
  rw [abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p];linarith

theorem band_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (r : 1/3 < R) (a : Color) (k : ℤ) : Bnd (term X R a k) (6^k.natAbs) := by
  rw [term]
  split
  · subst k
    simpa using masked_bnd X (mask_ok a)
  split
  · exact unit_power (rotate_bound X r _) _
  exact Bnd.zero.mono (by positivity)

omit [DecidableEq X] in
theorem select {I : Type} [AddCommMonoid I] (f : Op (Spins X) → I)
    (s : Finset ℤ) (D : ℤ → Op (Spins X)) (a : ∀ k, Shifts (D k) k)
    (v : ∀ k, k ≠ l → Shifts (D k) k → f (D k) = 0)
    (z : f (∑ k ∈ s, D k) = ∑ k ∈ s, f (D k)) :
    f (∑ k ∈ s, D k) = if l ∈ s then f (D l) else 0 := by
  rw [z]
  split
  · next h => exact sum_eq_single_of_mem _ h (fun k _ b => v k b (a k))
  next h => exact sum_eq_zero (fun k d => v k (ne_of_mem_of_not_mem d h) (a k))

theorem chrono_add (c h : ℝ) (q : Visits) (A B : Op (Spins X)) :
    chrono c h (A+B) q = chrono c h A q + chrono c h B q := by
  simp only [chrono,mul_add,add_mul,trace_add,add_div]

theorem chrono_smul (c h u : ℝ) (q : Visits) (M : Op (Spins X)) :
    chrono c h (u • M) q = u * chrono c h M q := by
  simp only [chrono,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,mul_div_assoc]

theorem chrono_sum (c h : ℝ) (q : Visits) (s : Finset ℤ) (D : ℤ → Op (Spins X)) :
    chrono c h (∑ k ∈ s, D k) q = ∑ k ∈ s, chrono c h (D k) q := by
  simp only [chrono,Finset.mul_sum,Finset.sum_mul,trace_sum,Finset.sum_div]

def demand (q : Visits) := -Moment.total (bareList q)

theorem demand_le (q : Visits) : (demand q).natAbs ≤ q.length := by
  simpa [demand,bareList] using total_size (bareList q)

theorem pick_band (X : Type) [Fintype X] [DecidableEq X] (R c h : ℝ) (a : Color)
    (q : Visits) :
    chrono c h (insertColor X R a) q =
    if demand q ∈ modes (Fintype.card X) then chrono c h (term X R a (demand q)) q else 0 := by
  exact select (fun M => chrono c h M q) _ _ (term_shift X R a)
    (fun _ z t => chrono_zero c h q t z) (chrono_sum c h q _ _)

end Phase
end HH
