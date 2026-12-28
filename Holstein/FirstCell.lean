module

public import Holstein.ReducePair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

variable {l : List (Visit X)} {w : Edge X → ℝ} {h D b : ℝ}

theorem scheduled (a : ∀ z ∈ l, Visit.valid z) : ∀ y ∈ visits l, Sound y := by
  intro y hy
  obtain ⟨z,r,q⟩ := List.mem_flatMap.mp hy
  exact z.sound (a z r) _ q

theorem inhabited (e : l ≠ []) : visits l ≠ [] := by
  cases l with
  | nil => contradiction
  | cons z l => simp [visits,Visit.plans]

variable [Nonempty X]

theorem projected (hw : Budget w D) (h : ℝ) (a : ∀ z ∈ l, Visit.valid z) (e : l ≠ []) :
    projectedTrace w h (visits l) = (spinTrace w h l:ℂ) :=
  tendsto_nhds_unique (first_limit hw h (scheduled a) (inhabited e)).1
    (reduce_limit w h l e)

theorem finite_cell (hw : Budget w D) (h : ℝ) (hb : 0 < b)
    (a : ∀ z ∈ l, Visit.valid z) (e : l ≠ []) :
    Tendsto (fun t => result w t h (visits l) / (partition w t (t^2*h) (b/t^2):ℂ))
      (𝓝[>] 0) (𝓝 ((spinTrace w h l : ℂ) / (Z (Flow.spin w h) (frame (Flow.spin w h)) b:ℂ))) := by
  rw [← projected hw h a e]
  exact normalized_limit hw h hb (scheduled a) (inhabited e)

omit [Nonempty X] in
theorem mismatch (w : Edge X → ℝ) (h : ℝ) {z : Visit X} (hz : z ∈ l)
    (m : z.x ≠ z.y ∨ z.u ≠ z.v) : spinTrace w h l = 0 := by
  have b : insertSpin w h z = 0 := by
    have a : ¬ (z.x = z.y ∧ z.v = z.u) :=
      fun d => m.elim (fun k => k d.1) (fun k => k d.2.symm)
    simp [insertSpin,spinUnit,a]
  have q : (0:Op (Spins X)) ∈ l.map (insertSpin w h) := List.mem_map.mpr ⟨_,hz,b⟩
  rw [spinTrace,List.prod_eq_zero q,trace_zero,mul_zero]

end EndTrace
end HH
