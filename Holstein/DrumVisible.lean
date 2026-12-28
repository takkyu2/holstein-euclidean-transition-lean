module

public import Holstein.DrumLift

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
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {δ C J K Z : Glow.Field 2 L} {I : Submodule ℝ (Glow.Field 2 L)} {u m₁ w₁ : ℝ}
variable {Φ : Token 2 L → Glow.Field 2 L} {p₀ : List (Token 2 L)}
    {T : Finset (Finset (Roads 2 L))} {W : Glow.Field 2 L → ℝ}
    {q : Loop.Tile 2 L ℤ} {s₀ : Flip.Sample 2 L}
    {V₀ : Finset (Sites 2 L) → Glow.Field 2 L → ℝ}
open Flip (Tracks piece residue bundle act orbit sites polar fine)

def charge (r : ℕ) := ENNReal.ofReal (depth r)
def allowance2 (r : ℕ) := ENNReal.ofReal (1-depth r/4)
def volume2 (L : ℕ) : ℝ≥0∞ := Fintype.card (Sites 2 L)

variable (r₀ : Flip.Scene b k X G U V₀)
    (s : Trunk.Scheme b k s₀.1 (polar G s₀.2) (sites X s₀.1) p ∅)

include r₀ s

theorem visible (e : cold k) (x y : Sites 2 L) :
    ∑ z, orbit act (p.map Token.core) (Flip.atom k U G
      (Wave.defect (pitch 0 (x+z) (y+z))) 0) s₀ ≤
    volume2 L * (allowance2 (sep x y) *
      orbit act (p.map Token.core) (Flip.atom k U G 1 0) s₀) := by
  obtain ⟨Φ,a,t⟩ := integer_offsets s
  obtain ⟨T,W,V,H,d,i,l,m⟩ := from_seed (Flip.start_seed r₀ s)
    s.plan r₀.par.side e (layout_of s) a
  have w (x y : Sites 2 L) :
      orbit act (p.map Token.core) (Flip.atom k U G (Wave.defect (pitch 0 x y)) 0) s₀ =
      wall V H 0 x y := by
    rw [wall_eq (m x y)]
    refine spin_orbit (pitch_zero x y) s.plan (fun α j => t α j _) ?_ U
    rw [Flip.remaining s.plan (by rw [s.all];exact Flip.fix_bundle G _ _ r₀.held),
      Flip.piece_empty]
    exact Flip.tracks_zero _
  simp only [w,Flip.normal r₀ s,← vault_eq l]
  simpa only [sum_const,card_univ,nsmul_eq_mul,volume2,allowance2] using d.power i x y

end Drum
end HH
