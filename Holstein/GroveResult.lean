module

public import Holstein.GrovePop
public import Holstein.GroveStream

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

def taxes (u : ℝ) (p : List (Token d L)) (F : Glow.Field d L) :=
  (p.map fun a => tax u a F).sum

structure Result (M : Finset (Sites d L)) (p : List (Token d L)) (u k : ℝ)
    (P U : Glow.Field d L → ℝ) (S : Finset (Finset (Roads d L)))
    (Q V : Glow.Field d L → ℝ) : Prop where
  safe : Safe S M
  stable : Profile (joint S) k (k/16) Q V
  elastic : ∃ w, 0 ≤ w ∧ Elastic V k w
  even : Twin V V
  bound : ∀ F, Q F ≤ P F + taxes u p F
  eq : ∀ (O : Glow.Field d L → ℝ≥0∞), Continuous O → (∀ x, O x ≠ ⊤) →
    (∀ a ∈ p, Quiet a O) → ∀ (X H J : Glow.Field d L), J ∈ spanOn (foot M) →
    observe (drift k H J V) O X = stream k U O X p H J

theorem Stack.end_result (r : Stack M [] S B u k N P U) (h : 1024 ≤ k) :
    Result M [] u k P U S P U := by
  have q := r.law.stable.profile
  refine ⟨r.safe,⟨q.valid,by linarith,by linarith,q.lines,?_,?_⟩,
    ⟨_,r.law.nn,r.law.elastic⟩,r.law.even,fun _ => by simp [taxes],fun _ _ _ _ _ _ _ _ => rfl⟩
  · intro v x
    linarith only [q.lo v x,mul_le_mul_of_nonneg_right (loss_small h N) (sq_nonneg ‖v‖)]
  intro v x
  linarith only [q.hi v x,mul_le_mul_of_nonneg_right (loss_small h N) (sq_nonneg ‖v‖)]

end Grove
end HH
