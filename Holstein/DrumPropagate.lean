module

public import Holstein.DrumAdvance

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

variable {h : E → ℂ} {D : E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Deflect.sub (d : Deflect l j h) (z : ℂ) : Deflect l j (fun y => h y-z) := by
  intro v b
  obtain ⟨w,g,u⟩ := d v b
  exact ⟨w,g,fun y => by simp only [u y]⟩

theorem decompose (p : Ready l U) (a : Cap h r) (D : E) (z : ℂ) (x) :
    avg l U (fun y => signal D y*(h y-z)) x +
      z*avg l U (fun y => signal D y-1) x =
      avg l U (fun y => signal D y*h y) x-z := by
  have e : (fun y => signal D y*(h y-z)) =
      fun y => signal D y*h y - signal D y*z := by ext;ring
  rw [e,p.sub (a.twist _) ((fix_cap z).twist D),p.minus (signal_cap D)]
  unfold avg
  rw [integral_mul_const];ring

theorem propagate (p : Profile I k (k/16) f U) (e : Elastic U k R) (n : 0 ≤ R)
    (a : space j ≤ I) (b : basis j) (t : space l ≤ I) (u : basis l) (v : Twin U U)
    (y : l.Perm (o++j)) (s : ‖D‖^2 ≤ k/10000000) (d : Deflect l j h) (w : Cap h r)
    (i : Tight l U h m) :
    RMS (law l U 0) (fun x => avg j U (fun y => signal D y*h y) x - m) (8/100*m) := by
  obtain ⟨h₀,h₁,h₂⟩ := i
  have q := ready p e n a b
  have z := ready p e n t u
  have j₁ := close_signal p t u v z s
  have j₂ := centered_step p e n a b t u y (D:=D) (by linarith only [s,p.strong])
    (d.sub m) (w.minus m) (by rw [z.minus w,h₁,sub_self]) h₂ j₁
  have g := j₂.add ((shrink z q y ((signal_cap D).minus 1) j₁).scale m)
  simp only [decompose q w,Complex.norm_real,Real.norm_of_nonneg h₀] at g
  exact g.mono (by linarith)

theorem Tight.norm (p : Ready l U) (i : Tight l U h m) :
    RMS (law l U 0) h (11/10*m) := by
  have := p.prob 0
  have a := i.2.2.add (RMS.const m)
  simp only [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg i.1] at a
  exact a.mono (by linarith)

theorem Tight.finish (p : Profile I k (k/16) f U)
    (t : space l ≤ I) (u : basis l) (z : Twin U U) (q : Ready l U) (s : ‖D‖^2 ≤ k/10000000)
    (w : Cap h r) (i : Tight l U h m) :
    9/10*m ≤ (avg l U (fun y => signal D y*h y) 0).re := by
  have j := (close_signal p t u z q s).prod (i.norm q)
  simp only [sub_mul,one_mul,integral_sub ((w.twist D).int q 0) (w.int q 0)] at j
  have a := (neg_le_abs _).trans (le_trans (Complex.abs_re_le_norm _) j)
  change -(avg l U (fun y => signal D y*h y) 0 - avg l U h 0).re ≤ _ at a
  rw [i.2.1,Complex.sub_re,Complex.ofReal_re] at a
  linarith only [i.1,a]

end Drum
end HH
