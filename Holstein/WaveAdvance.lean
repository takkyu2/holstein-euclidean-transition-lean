module

public import Holstein.WaveLocal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j : List E}

def Local (j : List E) (U V : E → ℝ) (v : E) :=
  (∀ x, ∀ y ∈ space j, rect U x v y = 0) ∧
  ∀ x, V (x+v)-U (x+v) = V x-U x

def Screen (I J : Submodule ℝ E) (l j : List E) (U V : E → ℝ) :=
  ∀ v ∈ J, v ∈ (space (l++j))ᗮ → ∃ w ∈ I, ‖w‖ ≤ ‖v‖/4 ∧ Local j U V (v-w)

theorem visible (p : allowed j U) (q : allowed j V)
    (c : Lip I (fill j k U) (fill j k V) s) (u : 0 ≤ s)
    (z : Screen I J l j U V) (t : v ∈ J) (e : v ∈ (space (l++j))ᗮ) (x : E) :
    |fill j k U x + shift v (fill j k V) x - (fill j k V x + shift v (fill j k U) x)| ≤
      s*‖v‖/4 := by
  obtain ⟨w,g,h,a,m⟩ := z v t e
  have i := silent p q k (a (x+w)) (fun _ _ => m _)
  rw [add_assoc,add_sub_cancel] at i
  rw [shift,shift]
  refine (le_of_eq (congrArg abs ?_)).trans ((c x w g).trans ?_)
  · linarith only [i]
  linarith only [mul_le_mul_of_nonneg_left h u]

theorem orthogonal (p : v ∈ (space (l++j))ᗮ) :
    v ∈ (space (project l j))ᗮ := Submodule.orthogonal_le (project_le l j) p

end Wave
end HH
