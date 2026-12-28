module

public import Holstein.DrumLocalize
public import Holstein.FlipCorrelation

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
def Pure (Φ : Token 2 L → Glow.Field 2 L) (p : List (Token 2 L)) :=
  ∀ α ∈ p, Φ α ∈ flat univ ∧ NeutralAt (box α.z (innerR α.n)) (Φ α)

theorem integer_offsets (s : Trunk.Scheme b k q G X p Y) :
    ∃ Φ, Pure Φ p ∧ ∀ α ∈ p, ∀ O, Flip.Tracks O (α.move+Φ α) α.wet (Flip.piece α.core (q,G)) := by
  have t (a : Token 2 L) : ∃ δ : Glow.Field 2 L, a ∈ p →
      (δ ∈ flat univ ∧ NeutralAt (box a.z (innerR a.n)) δ) ∧
      ∀ O, Flip.Tracks O (a.move+δ) a.wet (Flip.piece a.core (q,G)) := by
    by_cases d : a ∈ p
    · have g := s.parts a d
      obtain ⟨u,f,v,e,w⟩ := g.lift
      refine ⟨grad f,fun _ => ⟨⟨⟨f,fun _ _ => rfl⟩,neutral_of g.good e w (Subset.refl _)⟩,
        fun O => ⟨?_,g.wet⟩⟩⟩
      rw [e,sub_add_cancel]
      exact ⟨u,v,by rw [sub_self];exact (Rail.silent O).zero_mem⟩
    exact ⟨0,fun i => (d i).elim⟩
  choose Φ e using t
  exact ⟨Φ,fun a i => (e a i).1,fun a i => (e a i).2⟩

theorem local_choice (g : Stack ∅ (α::p) S B u k α.n Q U)
    (r : Plan k ∅ (α::p)) :
    ∃ A l, Chosen S α k U A l ∧ foot α.core ⊆ A ∧
      A ⊆ box α.z (patch α.n) ∧ box α.z (innerR α.n) ⊆ A := by
  obtain ⟨h,t⟩ := r.head
  have e : α.z ∈ cores ∅ (α::p) := mem_union_left _ h.center
  have y := patch_small h.positive
  have c := box_up α.z y
  have z := h.small
  obtain ⟨A,l,w,j⟩ := make_stage (by decide : 1 ≤ 2) g.law.tree g.safe e (inner_pos α.n)
    (N:=Grove.count α.n) (by have := h.positive;unfold Grove.count;omega)
    (le_refl (patch α.n)) (by omega) h.held (span_in h.inside h.shift)
    (fun A v p b => g.law.sep A v (clean_ins.mpr
      ⟨Or.inl (h.inside.trans p),t.clean (b.trans c)⟩)) k
  exact ⟨A,l,⟨w.inside.trans c,fun x d => lt_of_lt_of_le (w.poles_in x d) y,
    w.clean,w.patch,w.shield⟩,h.inside.trans j,w.inside,j⟩

theorem final_scene (g : Stack ∅ [] S B u k n Q U) (e : 3 ≤ L) (h : cold k)
    (d : Layout p₀) (w : Packed p₀ S) : Scene p₀ S k Q U := by
  have t := g.end_result h.min
  refine ⟨e,d,h,g.law.tree,w,t.stable,t.elastic,t.even,fun A a => g.law.sep _ a ?_⟩
  intro C i
  simp [regions,foot] at i
  exact Or.inl (by simp [i])

end Drum
end HH
