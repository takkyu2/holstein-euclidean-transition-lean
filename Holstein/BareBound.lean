module

public import Holstein.BareColor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}

open Color

def allowance (R : ℝ) (m : ℕ) :=
  1 + ∑ k ∈ modes m, |(quantum R)⁻¹|^k.natAbs

theorem allowance_pos (R : ℝ) (m : ℕ) : 0 < allowance R m := by
  unfold allowance;positivity

theorem band_cap (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (R : ℝ) (k : ℤ) (K : ℕ) :
    Bnd (sectionOp (bareBand X R k) K) (|(quantum R)⁻¹| ^ k.natAbs) := by
  have e : Bnd (sectionOp (dividePair X R) K) |(quantum R)⁻¹| := by
    have h := (bare_contraction X K).smul (quantum R)⁻¹
    rw [mul_one] at h
    exact h
  have p := unit_power e k.natAbs
  rw [← cut_power (divide_lower X R)] at p
  dsimp only [bareBand]
  split
  · exact p.T
  exact p

theorem term_cap (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (R : ℝ) (a : Color)
    (k : ℤ) (K : ℕ) :
    Bnd (sectionOp (bareTerm X R a k) K) (|(quantum R)⁻¹| ^ k.natAbs) := by
  rw [bareTerm]
  split
  · subst k
    simpa only [Int.natAbs_zero,pow_zero] using mask_contract X a K
  split
  · exact band_cap X R k K
  exact (Bnd.zero (I:=Basis X K)).mono (by positivity)

theorem color_cap (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (R : ℝ) (a : Color)
    (K : ℕ) :
    Bnd (sectionOp (bareColor X R a) K) (allowance R (Fintype.card X)) := by
  have i : sectionOp (bareColor X R a) K =
      ∑ k ∈ modes (Fintype.card X), sectionOp (bareTerm X R a k) K := by
    ext p q
    simp only [sectionOp,bareColor,submatrix_apply,Matrix.sum_apply]
  rw [i]
  exact (Bnd.sum (fun k _ => term_cap X R a k K)).mono
    (le_add_of_nonneg_left zero_le_one)

theorem qualify_scaled {I : Type} [Fintype I] {B : Op I} {a : ℝ}
    (p : 0 < a) (q : Bnd B a) : Bnd (a⁻¹ • B) 1 := by
  refine (q.smul _).mono ?_
  rw [abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']

end Phase
end HH
