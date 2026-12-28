module

public import Holstein.Gated

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}
variable {w : Edge X → ℝ} {D₀ h b a β C : ℝ} {z : List (Visit X)}

theorem color_control (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (R h : ℝ)
    (hβ : 0 < β) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a b : ℝ, ∀ z : List (Visit X),
      durationSpin b z = β → a + delays z = delaysOdd z → ∀ y : Color,
      ‖gated t h β b a (bareColor X R y) z‖ ≤ 2 * allowance R (Fintype.card X) := by
  filter_upwards [gate_bound X h hβ] with t g a b z u d y
  exact g _ _ (allowance_pos ..) (color_cap X R y) b a z u d

theorem color_limit [Nonempty X] (h R : ℝ) (y : Color) (s : ∀ r ∈ z, Visit.valid r)
    (hb : 0 < b) (ha : 0 ≤ a) (hβ : 0 < β) (u : durationSpin b z = β) :
    Tendsto (fun t => gated t h β b a (bareColor X R y) z) (𝓝[>] 0)
      (𝓝 ((exp (delaysOdd z / 8):ℂ) * normObservable h b (insertColor X R y) z)) := by
  rw [← full_projection]
  exact source_gate h _ (allowance_pos ..) (color_cap X R y) s hb ha hβ u

end Phase
end HH
