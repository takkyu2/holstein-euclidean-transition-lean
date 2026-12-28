module

public import Holstein.FlipFrame

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}

theorem Frame.legal (v : Params d L b k) (h : Frame b C q p Y) (g : Legal q)
    (i : A ∈ p) : Legal (Flip.mirror A q) := by
  obtain ⟨l,r,rfl⟩ := h.model v g (G:=0) (by simp [pi_pos.le])
  obtain ⟨a,y,rfl⟩ := List.mem_map.mp i
  obtain ⟨u,c⟩ := g
  obtain ⟨w,_,t,_⟩ := (r.parts _ y).lift
  exact ⟨u-w-w,by rw [Loop.C_sub,Loop.C_sub,c,t,mirror_eq]⟩

theorem each (v : Params d L b k) (C : Finset (Sites d L))
    (R : List (Finset (Sites d L)) → List (Finset (Sites d L)))
    (m : ∀ p, ∀ A ∈ R p, A ∈ p)
    (z : ∀ s : Sample d L, ¬ Legal s.1 → f s ≤ g s)
    (e : ∀ s : Sample d L, Legal s.1 → ∀ p Y, Frame b C s.1 p Y →
      orbit act (R p) f s ≤ orbit act (R p) g s) :
    (∑' s, f s) ≤ ∑' s, g s := by
  classical
  let W (s : Sample d L) := if Legal s.1 then R (front b C s.1) else []
  refine aggregate invol W ?_ ?_
  · intro s A i
    by_cases h : Legal s.1
    · have a := m _ A (show A ∈ R (front b C s.1) by simpa [W,h] using i)
      have y := chosen b C s.1
      have j := y.legal v h a
      simp only [W,act,ite_eq_left h,ite_eq_left j,(y.mirror a).eq.1]
    simp [W,h] at i
  intro s
  by_cases h : Legal s.1
  · simpa only [W,ite_eq_left h] using e s h _ _ (chosen b C s.1)
  simpa [W,h,orbit] using z s h

end Flip
end HH
