module

public import Holstein.DrumTower

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Cap.ex (a : Cap f r) : Cap (fun x => exp (f x)) (exp r) := by
  refine ⟨a.cont.rexp,fun x => ?_⟩
  rw [Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_exp]
  exact (le_abs_self _).trans (a.le x)

theorem perturb (p : Ready l U) (a : Cap f r) (q : allowed l (U-f)) (x) :
    avg l U (fun y => exp (f y)) x = exp (reduce l U x - reduce l (U-f) x) := by
  have i : test l U (fun y => ENNReal.ofReal (exp (f y))) = over l (flux (U-f)) := by
    unfold test
    congr 1
    funext y
    rw [flux,flux,Pi.sub_apply,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
    congr 2;ring
  rw [p.real_of a.ex (fun _ => (exp_pos _).le),i,over_flux q,flux,
    ENNReal.toReal_ofReal (exp_pos _).le,← Real.exp_add,← sub_eq_add_neg]

theorem perturb_allowed (e : Elastic U k R) (d : 0 ≤ R) (p : allowed l U) (a : Cap f r) :
    allowed l (U-f) := by
  induction l with
  | nil => trivial
  | cons v l ih =>
    obtain ⟨m,z⟩ := p
    have t := ih z
    have q := prepare e d z
    have b : Cap (fun y => exp (reduce l U y - reduce l (U-f) y)) (exp r) := by
      rw [← funext (perturb q a t)]
      exact a.ex.after q
    have h : Continuous (reduce l (U-f)) := by
      have g := b.cont.log (fun y => (exp_pos _).ne')
      simp only [Real.log_exp] at g
      convert q.red.sub g using 1
      ext y
      simp
    refine ⟨fun x => ?_,t⟩
    have u : Continuous (boltz (line (reduce l (U-f)) x v)) :=
      (h.comp (show Continuous (fun s : ℝ => x+s • v) by fun_prop)).neg.rexp
    refine ⟨fun _ => exp_pos _,u,((Density.int (m x)).const_mul (exp r)).mono'
      u.aestronglyMeasurable (Eventually.of_forall fun s => ?_)⟩
    have j := b.le (x+s • v)
    rw [Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_exp] at j
    simp only [boltz,line,Real.norm_of_nonneg (exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
    linarith only [j]

theorem product (p : Ready l U) (e : Elastic U k R) (d : 0 ≤ R) (a : Cap f r)
    (b : Cap g s) (q : ∀ y, ∀ v ∈ space l, f (y+v) + g (y-v) ≤ chord U y v) (x) :
    avg l U (fun y => exp (f y)) x * avg l U (fun y => exp (g y)) x ≤ 1 := by
  have w := perturb_allowed e d p.good a
  have t := perturb_allowed e d p.good b
  have i : 0 ≤ reduce l (U-f) x + reduce l (U-g) x - 2*reduce l U x := by
    refine transmit w t p.good (fun y v h => ?_) x
    simp only [Pi.sub_apply]
    have z := q y v h
    unfold chord at z
    linarith only [z]
  rw [perturb p a w,perturb p b t,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [i]

end Drum
end HH
