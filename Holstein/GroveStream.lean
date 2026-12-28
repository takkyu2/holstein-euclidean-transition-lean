module

public import Holstein.GroveChoose

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}
variable {a c : Token d L} {p q : List (Token d L)} {O : Glow.Field d L → ℝ≥0∞}

def stream (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (X : Glow.Field d L) : List (Token d L) → Glow.Field d L → Glow.Field d L → ℝ≥0∞
  | [], H,J => observe (drift k H J U) O X
  | a::p,H,J => ∑ b, stream k U O X p (H+turn a.move b) (J+turn a.wet b)

def Quiet (a : Token d L) (O : Glow.Field d L → ℝ≥0∞) :=
  ∀ l, (∀ x ∈ l, sep x a.z < outer a.n) → Blind (layer l) O

theorem stream_step (p₀ : Patch A l F G U)
    (e : Reserve I k m P B δ U) (j : flat univ ≤ I)
    (q₀ : Elastic U k u) (w : 0 ≤ u) (s : Continuous O) (c : Blind (layer l) O)
    (f : ∀ x, O x ≠ ⊤) (d₀ : ∀ a ∈ p, a.wet ∈ spanOn Aᶜ)
    (H : Glow.Field d L) {J : Glow.Field d L} (y : J ∈ spanOn Aᶜ) (X : Glow.Field d L) :
    stream k (settle l k F G U) O X p H J =
      ∑ b, stream k U O X p (H+turn F b) (J+turn G b) := by
  induction p generalizing H J with
  | nil => exact p₀.future e j q₀ w s c f H y X
  | cons a p ih =>
    simp only [stream]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [ih (fun v t => d₀ v (List.mem_cons_of_mem _ t)) _
      ((spanOn _).add_mem y (turn_mem (d₀ a List.mem_cons_self) b))]
    exact sum_congr rfl fun i _ => by rw [add_right_comm H,add_right_comm J]

end Grove
end HH
