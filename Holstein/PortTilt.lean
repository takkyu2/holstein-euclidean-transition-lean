module

public import Holstein.PortHolder

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {A : Type} {l : Filter A} {m : A → ℕ} {q : A → Visits} {w : Text}
    {c H x y r : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}
    {g : A → Cell.Spin → ℝ} {G : Cell.Spin → ℝ}


def damped (u : ℂ) (p : Cell.Spin) : ℂ :=
  Complex.exp (u * ((p.1+p.2:ℝ):ℂ) - 2*(‖u‖:ℂ))

def projection (b : Bool) (z : ℂ) := if b then z.im else z.re
def shade (b : Bool) (u : ℂ) (p : Cell.Spin) := projection b (damped u p)

theorem shade_bound (b : Bool) (u : ℂ) : Masked (shade b u) := by
  intro p hp
  have d : |p.1.1+p.2.1| ≤ 2 := by
    obtain ⟨a,c⟩ := Cell.Valid.fst hp.1
    obtain ⟨d,e⟩ := Cell.Valid.fst hp.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have k (z : ℂ) : |projection b z| ≤ ‖z‖ := by
    cases b
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  refine (k _).trans ?_
  rw [damped,Complex.norm_exp,Real.exp_le_one_iff]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,mul_zero,sub_zero]
  have e := (le_abs_self (u.re * (p.1.1 + p.2.1))).trans
    ((abs_mul ..).le.trans (mul_le_mul (Complex.abs_re_le_norm u) d (abs_nonneg _) (norm_nonneg _)))
  linarith

theorem shade_limit {u : A → ℂ} {U : ℂ} (t : Tendsto u l (𝓝 U)) (b : Bool) :
    MaskLimit l (fun i => shade b (u i)) (shade b U) := by
  have a : Continuous (fun z : ℂ × Point => chargeRead (shade b z.1) z.2) := by
    cases b <;> simp only [chargeRead,shade,projection,Bool.false_eq_true,↓reduceIte,damped] <;>
      fun_prop
  have d : Continuous (shade b U) := by
    cases b <;> unfold shade <;> simp only [projection,Bool.false_eq_true,↓reduceIte,damped] <;>
      fun_prop
  refine ⟨Eventually.of_forall (fun _ => shade_bound _ _),d,shade_bound _ _,fun ε he => ?_⟩
  have f : Continuous (fun p => chargeRead (shade b U) p) := d.comp (by
    fun_prop : Continuous (fun p : Point => (p.1.1,p.2.1)))
  let s := {p : ℂ × Point | |chargeRead (shade b p.1) p.2 - chargeRead (shade b U) p.2| < ε}
  have c : IsOpen s := isOpen_lt (a.sub (f.comp continuous_snd)).abs continuous_const
  have w : ({U} : Set ℂ) ×ˢ states ⊆ s := by
    rintro ⟨i,p⟩ ⟨rfl : i = U,_⟩
    simp [s,he]
  obtain ⟨v,w,hv,_,g,k,o⟩ := generalized_tube_lemma isCompact_singleton states_compact c w
  filter_upwards [t.eventually (hv.mem_nhds (g (Set.mem_singleton U)))] with i hi p hp
  exact le_of_lt (o (a:=(u i,p)) ⟨hi,k hp⟩)

end Port
end HH
