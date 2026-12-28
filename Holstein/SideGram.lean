module

public import Holstein.ReadGroup

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

def transverse (X : Type) [Fintype X] [DecidableEq X] (b e : Bool) :=
  if e then climb X b else (climb X b)ᵀ

def rung (X : Type) [Fintype X] [DecidableEq X] (e : Bool) :=
  if e then ladder X else (ladder X)ᵀ

def sqAmp (e : Bool) (i : GroupState X) :=
  (size X)⁻¹ * (size X)⁻¹ * (if e then rSq i else lSq i)

theorem transverse_T (X : Type) [Fintype X] [DecidableEq X] (b e : Bool) :
    (transverse X b e)ᵀ = transverse X b (!e) := by cases e <;> simp [transverse]

theorem see_transverse (X : Type) [Fintype X] [DecidableEq X] (b e : Bool) :
    see (transverse X b e) = (size X)⁻¹ • side b (rung X e) := by
  cases e <;> simp [transverse,see_T,see_climb,side_T,rung]

theorem sq_gram (X : Type) [Fintype X] [DecidableEq X] (e : Bool) :
    (rung X e)ᵀ * rung X e = diagonal (fun i => if e then rSq i else lSq i) := by
  cases e <;> simp [rung,ladder_norm,ladder_norm_T]

theorem see_sq (X : Type) [Fintype X] [DecidableEq X] (b e : Bool) :
    see ((transverse X b e)ᵀ * transverse X b e) =
    diagonal (fun i => sqAmp e (pick b i)) := by
  rw [see_mul,see_T,see_transverse,transpose_smul,side_T,smul_mul_assoc,mul_smul_comm,
    side_mul,sq_gram,side_diag,smul_smul]
  ext i j
  by_cases h : i=j <;> simp [sqAmp,h]

theorem see_mix (X : Type) [Fintype X] [DecidableEq X] (e : Bool) :
    see ((transverse X true e)ᵀ * transverse X false e) =
      ((size X)⁻¹ * (size X)⁻¹) • (if e then bridge X else (bridge X)ᵀ) := by
  rw [see_mul,see_T,see_transverse,see_transverse,transpose_smul,side_T,smul_mul_assoc,
    mul_smul_comm,smul_smul]
  cases e <;> simp [side,rung,Macro.bridge,ten_T,ten_mul]

theorem amp_match (e : Bool) (i : GroupState X) :
    4 * sqAmp e i = (bloch i).2^2 + 2 * (topZ i + sign e * totalZ i) / size X ^ 2 := by
  simp only [bloch,div_pow,radius_sq,sqAmp,rSq,lSq,eig_top]
  cases e <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> ring

theorem amp_bound [Nonempty X] (e : Bool) (i : GroupState X) :
    |sqAmp e i - ((bloch i).2 / 2)^2| ≤ 1 / size X := by
  have p := size_pos X
  have u := covers i
  have r := top_bound i
  have l : |topZ i + sign e * totalZ i| ≤ 2 * size X := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (top_nn _),abs_mul,sign_abs,one_mul]
    linarith
  have q := amp_match e i
  rw [show sqAmp e i - ((bloch i).2 / 2)^2 = (topZ i + sign e * totalZ i)/(2*size X ^ 2)
    by rw [mul_div_assoc] at q; rw [show (topZ i + sign e * totalZ i)/(2*size X ^ 2) = (topZ i + sign e * totalZ i)/size X ^ 2/2 by ring];linarith,abs_div,abs_of_pos (by positivity :
      0 < 2 * size X ^ 2)]
  field_simp
  linarith

end Moment
end HH
