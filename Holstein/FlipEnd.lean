module

public import Holstein.FlipQuadratic

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L}
    {k : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U : Glow.Field d L → ℝ} {V : Finset (Sites d L) → Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}
variable (r : Scene b k C G U V)
    (s : Scheme b k s₀.1 (polar G s₀.2) (sites C s₀.1) l Y)

include r s

theorem paid_last (u : Y.Nonempty) (h : Carries 1 H (Loop.trim s₀.1 Y))
    (g : cut (flat univ) H = H) (p : Probe k D) :
    fuel (unit b) l D * Rail.total k U D l H (coreField Y G s₀.2) ≤
      weighted D (fun x => orbit act (l.map Token.core) (fine b k C G U V x) s₀) := by
  let w := fun x => orbit act (l.map Token.core) (fine b k C G U V x) s₀
  obtain ⟨x,_,m⟩ := exists_min_image univ w univ_nonempty
  refine (last_fee r s u h g p x).trans ?_
  exact (weighted_const D (w x)).symm.le.trans
    (weighted_mono D (fun y => m y (mem_univ y)))

theorem charge_last (u : Y.Nonempty) (p : Probe k D) :
    tilt k D * (orbit act (l.map Token.core) (atom k U G 1 D) s₀ +
      orbit act (l.map Token.core) (atom k U G 1 (-D)) s₀) ≤
      2*orbit act (l.map Token.core) (atom k U G 1 0) s₀ +
        2*weighted D (fun x => orbit act (l.map Token.core) (fine b k C G U V x) s₀) := by
  obtain ⟨H,t,g⟩ := (show Legal (Loop.trim s₀.1 Y) from s.left).transverse
  rw [whole r s t,whole r s t,whole r s t]
  refine ((prepared r s).sum (mask_on _ _) (support_curl t.encodes) D).trans
    (add_le_add_right ?_ _)
  rw [mul_add,two_mul]
  have a := paid_last r s u t g p.neg
  simp only [fuel_neg,weighted,PiLp.neg_apply,neg_sq] at a
  exact add_le_add (paid_last r s u t g p) a

end Flip
end HH
