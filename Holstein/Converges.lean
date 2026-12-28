module

public import Holstein.Slices

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

variable {T : Type} {l : Filter T} {i j : T → ℕ}
variable [Nonempty X] {q : List (Event X)}

theorem change (hw : Budget w D) (t μ : ℝ) (r : Regular q) (u : q ≠ [])
    (h : ∀ p, i p ≤ j p) (a : Tendsto i l atTop) :
    Tendsto (fun p => dist (approximate w t μ q (i p)) (approximate w t μ q (j p))) l (𝓝 0) := by
  have g := close_product (l:=l) (I:=fun p => Basis X (j p))
    (fun p => aligned w t μ (h p)) (fun p => letter w t μ (j p)) q
    (fun y hy => (close_kernels hw t μ (r y hy).1 h a).mul
      (Close.same (fun p => accepted oddSector ((r y hy).2 (j p)))))
  simpa only [align_trace w t μ _ q u,approximate] using g.tends

theorem cauchy {v : ℕ → ℂ}
    (e : ∀ i j : ℕ × ℕ → ℕ, (∀ p, i p ≤ j p) → Tendsto i atTop atTop →
      Tendsto (fun p => dist (v (i p)) (v (j p))) atTop (𝓝 0)) :
    CauchySeq v := by
  have a : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n,n)] with p h using h.1
  have b : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n,n)] with p h using h.2
  let j := fun p : ℕ × ℕ => max p.1 p.2
  have d := (e _ j (fun _ => le_max_left _ _) a).add (e _ j (fun _ => le_max_right _ _) b)
  rw [zero_add] at d
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
    (fun p => dist_nonneg) (fun p => dist_triangle_right _ _ _)

def full (w : Edge X → ℝ) (t μ : ℝ) (q : List (Event X)) :=
  limUnder atTop (approximate w t μ q)

theorem convergence (hw : Budget w D) (t μ : ℝ) (r : Regular q) (u : q ≠ []) :
    Tendsto (approximate w t μ q) atTop (𝓝 (full w t μ q)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy
    (fun _ _ => change hw t μ r u)))

end Word
end HH
