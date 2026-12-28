module

public import Holstein.Converges

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

variable [Nonempty X] {q : List (Event X)}

theorem extended_T2 (hw : Budget w D) (a : allowance X D t μ ≤ 1/48)
    (b : 256 * vol X + 2 ≤ β) (g : Regular q) (e : lengthSum q = β) :
    ‖full w t μ q‖ / partition w t μ β ≤ 2 * exp (-bill q/8) := by
  have p := vol_pos X
  have z : 1 ≤ β := by linarith
  have u : q ≠ [] := by rintro rfl; simp [lengthSum] at e;linarith
  choose U y using fun k => exists_frame k w t
  apply le_of_tendsto ((convergence hw t μ g u).norm.div
    (partition_limit hw z y μ) (partition_pos hw t μ z).ne')
  refine Eventually.of_forall fun k => ?_
  obtain ⟨d,r,s⟩ := sliced q k g
  have w' := physical_T2 hw (y k) a b 1 unit_id _ d (r.trans e)
  rw [← identify,s] at w'
  exact w'

theorem full_T2 (hw : Budget w D) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : List (Event X), Regular q → lengthSum q = b/t^2 →
      Tendsto (approximate w t (t^2*h) q) atTop (𝓝 (full w t (t^2*h) q)) ∧
      ‖full w t (t^2*h) q‖ / partition w t (t^2*h) (b/t^2) ≤ 2 * exp (-bill q/8) := by
  filter_upwards [trace_schedule (X:=X) D h hb] with t ht q g e
  refine ⟨convergence hw _ _ g ?_,extended_T2 hw ht.1 ht.2 g e⟩
  rintro rfl
  have v := vol_pos X
  simp [lengthSum] at e
  linarith [ht.2]

end Word
end HH
