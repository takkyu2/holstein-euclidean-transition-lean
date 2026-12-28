module

public import Holstein.TriJump
public import Holstein.CellCompare

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Macro Wall Wall.Model Tri

variable {d m N : ℕ} [NeZero m] {c H x y k u t q z : ℝ} {s : Cell.Spin}

def atTilt (m : ℕ) (c k t q u : ℝ) := field m t (tunedField (Fin m) c k q u)

def residual (d m : ℕ) [NeZero m] (c k t q z u : ℝ) :=
  perBulk d m c t (tunedField (Fin m) c k q u) - (2*z/q)*u

theorem rises (m : ℕ) [NeZero m] (g : 0 < t) (a : 0 < q) (h : 0 < c) :
    StrictMono (atTilt m c k t q) := by
  intro u v i
  exact mul_lt_mul_of_pos_left
    (add_lt_add_right (div_lt_div_of_pos_right i (mul_pos (mul_pos h (size_pos (Fin m))) a)) _)
    (scale_pos m g)

theorem convert_deriv {A B : Set ℝ} {r : ℝ}
    (g : 0 < t) (a : 0 < q) (h : 0 < c)
    (f : HasDerivWithinAt (bulk d m t (beta c m t)) r B (atTilt m c k t q u))
    (b : Set.MapsTo (atTilt m c k t q) A B) :
    HasDerivWithinAt (residual d m c k t q z) (2*(r-z)/q) A u := by
  have t₀ : HasDerivAt (atTilt m c k t q) (scale m t * (1/(c*size (Fin m)*q))) u :=
    (((hasDerivAt_id' u).div_const (c*size (Fin m)*q)).const_add k).const_mul (scale m t)
  have r₀ := ((f.comp u t₀.hasDerivWithinAt b).const_mul (2*m*beta c m t)).sub
    (((hasDerivAt_id' u).const_mul (2*z/q)).hasDerivWithinAt)
  have i := scale_pos m g
  have l : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  convert r₀ using 1 <;> try rfl
  simp only [size,Fintype.card_fin,beta]
  field_simp

end Z8
end HH
