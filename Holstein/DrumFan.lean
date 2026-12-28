module

public import Holstein.DrumStage

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {δ C J K Z : Glow.Field 2 L} {I : Submodule ℝ (Glow.Field 2 L)} {u m₁ w₁ : ℝ}
variable {Φ : Token 2 L → Glow.Field 2 L} {p₀ : List (Token 2 L)}
    {T : Finset (Finset (Roads 2 L))} {W : Glow.Field 2 L → ℝ}
    {q : Loop.Tile 2 L ℤ} {s₀ : Flip.Sample 2 L}
    {V₀ : Finset (Sites 2 L) → Glow.Field 2 L → ℝ}
def fan (Φ : Token 2 L → Glow.Field 2 L) (k : ℝ) (U : Glow.Field 2 L → ℝ)
    (D : Glow.Field 2 L) (h : Glow.Field 2 L → ℂ) :
    List (Token 2 L) → Glow.Field 2 L → Glow.Field 2 L → ℝ≥0∞
  | [], C,J => port k U D h C J
  | α::p,C,J => ∑ b, fan Φ k U D h p (C+Globe.turn (α.move+Φ α) b) (J+Globe.turn α.wet b)

theorem fan_step (a : Patch A l F G U) (v : Globe.Reserve I k m₁ Q B w₁ U)
    (i : flat univ ≤ I) (e : Elastic U k u) (y : 0 ≤ u) (d : δ ∈ flat univ)
    (q : Cap h 1) (c : ∀ α ∈ p, α.wet ∈ spanOn Aᶜ) (Φ : Token 2 L → Glow.Field 2 L)
    (C D : Glow.Field 2 L) (j : J ∈ spanOn Aᶜ) :
    fan Φ k (settle l k F G U) D (fuse l k F G δ D U h) p C J =
    ∑ b, fan Φ k U D h p (C+Globe.turn (F+δ) b) (J+Globe.turn G b) := by
  induction p generalizing C J with
  | nil => exact switch a v i e y d q j C D
  | cons α p ih =>
    simp only [fan]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [ih (fun z t => c _ (List.mem_cons_of_mem _ t)) _
      ((spanOn _).add_mem j (turn_mem (c _ List.mem_cons_self) b))]
    exact sum_congr rfl fun _ _ => by rw [add_right_comm C,add_right_comm J]

theorem remaining_off (q : Plan k ∅ (α::p)) (c : Chosen S α k U A l) :
    ∀ β ∈ p, β.wet ∈ spanOn Aᶜ := by
  intro β t
  have e := q.head.2.away.mono_right c.inside
  exact to_off (e.mono_left (regions_sub (in_regions.mpr (Or.inr ⟨β,t,rfl⟩))))
    (q.tail.member β t).1.shift

theorem unchanged (k : ℝ) (U : Glow.Field 2 L → ℝ) (C : Glow.Field 2 L) :
    observe U 1 C = stream k U 1 0 [] C 0 := by
  rw [stream,observe,observe,test_drift,zero_add]
  rw [show adjust k C 0 1 = 1 by funext x;simp [adjust,Wave.base]]

theorem consume (g : Stack ∅ (α::p) S B u k α.n Q U) (r : Plan k ∅ (α::p))
    (a : Chosen S α k U A l) (C : Glow.Field 2 L) :
    stream k (settle l k α.move α.wet U) 1 0 p C 0 = stream k U 1 0 (α::p) C 0 := by
  conv_rhs => rw [stream]
  exact stream_step a.patch g.law.stable (joint_le _) g.law.elastic g.law.nn
    continuous_const (fun _ _ _ => rfl) (fun _ => ENNReal.one_ne_top)
    (remaining_off r a) C (Submodule.zero_mem _) 0

end Drum
end HH
