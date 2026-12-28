module

public import Holstein.KeelTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {N : ℕ} [NeZero N] {n : ℤ}
variable (S : Trial ρ₀) [NeZero S.m] (s : 2*(S.m+1) < N)
    {V : Type} [Fintype V] [DecidableEq V]
variable (a : V → Color) (u : ℝ) (f : V → ℝ) (k : V → ℤ) (z : ∀ v, k v ∈ modes 1)
    {E : Type} [Fintype E] (g : E → V × V) (q : E → ℂ)

omit [NeZero S.m] in
theorem real (D : E → ℝ) :
    let t := Bend.entry S g (fun e => (D e:ℂ)) (tags a u f)
    (t.re:ℂ) = t :=
  Complex.conj_eq_iff_re.mp (Sprig.real S g (tags a u f) (v:=u) (fun _ => rfl) D)

theorem tone_pair (x y : V) : (tone (dipole x y) f).re = cos (f x-f y) := by
  have w (v : V) : character (f v) (dipole x y v) =
      (if x = v then wave (f v) (-1) else 1) * (if y = v then wave (f v) 1 else 1) := by
    unfold dipole character
    split_ifs <;> simp [wave,← Complex.exp_add]
  simp only [tone,w,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true]
  rw [wave,wave,← Complex.exp_add,Complex.exp_re,← cos_neg (f x-f y)]
  simp [sub_eq_add_neg,add_comm]

omit [NeZero S.m] in
theorem pair_re (D : E → ℝ) (x y : V) :
    let t := Bend.entry S g (fun e => (D e:ℂ)) (tags a u f)
    (tone (dipole x y) f * t).re = cos (f x-f y) * t.re := by
  have b := congrArg Complex.im (real S a u f g D)
  rw [Complex.ofReal_im] at b
  simp only [Complex.mul_re,tone_pair,← b,mul_zero,sub_zero]

end Keel
end HH
