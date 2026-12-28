module

public import Holstein.RailFiber

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

def Legal (q : Loop.Tile d L ℤ) := ∃ u, Loop.C u = q

open scoped Classical in
def massAt (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (D J : Glow.Field d L) (q : Loop.Tile d L ℤ) :=
  if h : Legal q then fiber k U O D (Loop.lift h.choose) J else 0

theorem mass_repr (e : Carries O H q) (p : periodic O)
    (k : ℝ) (U : Glow.Field d L → ℝ) (D J : Glow.Field d L) :
    massAt k U O D J q = fiber k U O D H J := by
  have y : Legal q := by obtain ⟨u,m,_⟩ := e;exact ⟨u,m⟩
  rw [massAt,dite_eq_left y]
  exact (e.fiber_eq p y.choose_spec k U D J).symm

theorem carry_cut (u : Loop.Chain d L ℤ) :
    Carries 1 (cut (flat univ) (Loop.lift u)) (Loop.C u) := by
  refine ⟨u,rfl,silent_one ?_⟩
  rw [← neg_sub]
  exact (flat univ).neg_mem (cut_dif ..)

theorem Legal.transverse (g : Legal q) :
    ∃ H, Carries 1 H q ∧ cut (flat univ) H = H := by
  obtain ⟨u,rfl⟩ := g
  exact ⟨_,carry_cut u,cut_eq (cut_orth _ _)⟩

theorem encode_wind (e : Loop.encodes H q) (w : Fin d → ℤ) :
    Loop.encodes (H+wind L w) q := by
  intro x i j
  rw [← e]
  have a := wind_curl w x i j
  simp only [Glow.curl,PiLp.add_apply] at a ⊢
  linarith only [a]

theorem fixed_wind (e : cut (flat univ) H = H) (w : Fin d → ℤ) :
    cut (flat univ) (H+wind L w) = H+wind L w := by
  rw [cut_add,e,wind_fixed]

end Rail
end HH
