module

public import Holstein.DrumEnvelope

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

def Tight (l : List E) (U : E → ℝ) (h : E → ℂ) (m : ℝ) :=
  0 ≤ m ∧ avg l U h 0 = (m:ℂ) ∧ RMS (law l U 0) (fun y => h y - m) (m/10)

theorem close_signal (p : Profile I k (k/16) f U)
    (t : space l ≤ I) (u : basis l) (z : Twin U U) (q : Ready l U) (s : ‖D‖^2 ≤ k/10000000) :
    RMS (law l U 0) (fun y => signal D y - 1) (1/1000) := by
  refine ((signal_cap D).minus 1).rms q 0 (by norm_num) ?_
  exact (unit_cost q (p.rigid t) z u (s:=1/16000000)
    (by linarith only [s,p.strong]) (by norm_num) (by norm_num)).trans (by norm_num)

theorem shift_mean (p : Ready l U) (a : Cap h r) (e : avg l U h 0 = 0)
    (m : RMS (law l U 0) h b) (z : RMS (law l U 0) (fun y => signal D y-1) s) :
    ‖avg l U (fun y => signal D y * h y) 0‖ ≤ s*b := by
  have j := z.prod m
  simp only [sub_mul,one_mul,integral_sub ((a.twist D).int p 0) (a.int p 0)] at j
  unfold avg at e
  rw [e,sub_zero] at j
  exact j

theorem centered_step (p : Profile I k (k/16) f U) (e : Elastic U k R) (n : 0 ≤ R)
    (a : space j ≤ I) (b : basis j) (t : space l ≤ I) (u : basis l)
    (y : l.Perm (o++j)) (s : ‖D‖^2 ≤ k/10000) (d : Deflect l j h) (w : Cap h r)
    (i : avg l U h 0 = 0) (m : RMS (law l U 0) h c)
    (z : RMS (law l U 0) (fun y => signal D y - 1) (1/1000)) :
    RMS (law l U 0) (avg j U (fun y => signal D y*h y)) (79/100*c) := by
  have q := ready p e n a b
  have v := ready p e n t u
  have := v.prob 0
  let H := avg j U (fun y => signal D y*h y)
  have C : Cap H r := (w.twist D).after q
  have d₁ : 0 ≤ c := m.nn
  have g : RMS (law l U 0) (fun y => H y - avg l U H 0) (78/100*c) := by
    refine (C.minus _).rms v 0 (by positivity) ?_
    have k := contract p e n a b t u y s d w 0
    refine k.trans (le_trans (mul_le_mul_of_nonneg_left m.le (by norm_num : (0:ℝ) ≤ 3/5)) ?_)
    linarith only [sq_nonneg c]
  have o₁ : ‖avg l U H 0‖ ≤ 1/1000*c := by
    unfold H;rw [tower v q y (w.twist D)]
    exact shift_mean v w i m z
  have o₂ := g.add ((RMS.const _).mono o₁)
  simp only [sub_add_cancel] at o₂
  exact o₂.mono (by linarith only [d₁])

end Drum
end HH
