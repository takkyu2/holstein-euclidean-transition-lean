module

public import Holstein.DrumVisible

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
open Flip (orbit act polar sites fine)

omit [NeZero L] in
theorem full_credit (v : L ≤ 2*outer n+1) (w : 0 < n) :
    2 * ((L:ℝ)+1) ≤ unit (8192*n) := by
  have y : 8 * outer n ≤ 2^(8192*n) := by
    rw [outer,show 8 = 2^3 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have : 2*(L+1) ≤ 2^(8192*n) := by have := outer_one n;omega
  unfold unit;exact_mod_cast this

theorem priced (s₁ : Trunk.Scheme b k q G X p Y) (w : Y.Nonempty) (x y : Sites 2 L) :
    2 ≤ charge (sep x y) * Rail.credit b q Y := by
  have e : (2:ℝ) ≤ depth (sep x y) * unit (8192*Trunk.rank b (Trunk.load q) Y) := by
    refine le_trans ?_ (mul_le_mul ((depth_big L).trans (depth_mono (sep_bound x y)))
      (full_credit (s₁.big w) (Trunk.rank_pos ..)) (by positivity) (depth_pos _).le)
    exact le_of_eq (by field_simp)
  rw [charge,Rail.credit,← ENNReal.ofReal_mul (depth_pos _).le,← ENNReal.ofReal_ofNat (n:=2)]
  exact ENNReal.ofReal_le_ofReal e

variable (r₀ : Flip.Scene b k X G U V₀)
    (s₁ : Trunk.Scheme b k s₀.1 (polar G s₀.2) (sites X s₀.1) p Y)

include r₀ s₁

theorem terminal (w : Y.Nonempty) (x y : Sites 2 L) (F : Glow.Field 2 L) :
    orbit act (p.map Token.core) (Flip.atom k U G (Wave.defect F) 0) s₀ ≤
    charge (sep x y) * orbit act (p.map Token.core) (fine b k X G U V₀ x) s₀ := by
  have a : Flip.Frame b X s₀.1 (p.map Token.core) Y := s₁.scan
  rw [Flip.end_fee a w]
  have u := Flip.reduce_credit r₀ s₁ (Flip.last_bill w b s₀.1 (p.map Token.core) x)
  rw [Rail.tail_list s₁] at u
  refine (Flip.gap ..).trans ((mul_le_mul_of_nonneg_right (priced s₁ w x y) bot_le).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left u bot_le

theorem sign_sum (e : cold k) (x y : Sites 2 L) :
    ∑ z, orbit act (p.map Token.core) (Flip.atom k U G
      (Wave.defect (pitch 0 (x+z) (y+z))) 0) s₀ ≤
    volume2 L * (allowance2 (sep x y) * orbit act (p.map Token.core) (Flip.atom k U G 1 0) s₀ +
      charge (sep x y) * orbit act (p.map Token.core) (fine b k X G U V₀ x) s₀) := by
  rw [mul_add]
  by_cases t : Y = ∅
  · subst Y;exact (visible r₀ s₁ e x y).trans le_self_add
  refine le_trans ?_ le_add_self
  simpa only [sum_const,card_univ,nsmul_eq_mul,volume2] using
    sum_le_sum (s:=univ) (fun z _ => terminal r₀ s₁ (nonempty_iff_ne_empty.mpr t) x y
      (pitch 0 (x+z) (y+z)))

end Drum
end HH
