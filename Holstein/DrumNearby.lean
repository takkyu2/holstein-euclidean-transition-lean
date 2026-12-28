module

public import Holstein.DrumReserve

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

variable {h i : E → ℂ} {D : E}

def Nearby (l : List E) (U : E → ℝ) (h : E → ℂ) (K : (E → ℂ) → Prop)
    (a b : ℝ) := ∃ H m, K H ∧ a ≤ m ∧ Tight l U H m ∧
    RMS (law l U 0) (fun y => h y-H y) b

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rms_zero (l : List E) (U : E → ℝ) (h : E → ℂ) (t : 0 ≤ b) :
    RMS (law l U 0) (fun y => h y-h y) b := by
  simp only [sub_self]
  exact ⟨t,MemLp.zero,by simp [sq_nonneg]⟩

theorem nearby_large (p : Ready l U) (h₀ : Cap h 1) (K : (E → ℂ) → Prop)
    (i : K (fun _ => 1)) (v : a ≤ 1) (w : 2 ≤ b) : Nearby l U h K a b := by
  have := p.prob 0
  refine ⟨fun _ => 1,1,i,v,⟨by norm_num,by simp [p.const],?_⟩,?_⟩
  · simp only [Complex.ofReal_one]
    exact rms_zero _ _ (fun _ => 1) (by norm_num)
  exact ((h₀.minus 1).trivial p 0).mono (b:=b) (by rw [norm_one];linarith)

theorem rms_shift (p : Ready l U) (q : Ready j U) (a : Cap h r) (b : Cap i s)
    (e : l.Perm (o++j)) (w : RMS (law l U 0) (fun y => h y - i y) t) (D : E) :
    RMS (law l U 0) (fun x => avg j U (fun y => signal D y*h y) x -
      avg j U (fun y => signal D y*i y) x) t := by
  have k : RMS (law l U 0) (fun y => signal D y * (h y-i y)) t := by
    refine ((a.sub b).twist D).rms p _ w.nn ?_
    simp only [norm_mul,signal,spin_norm,one_mul]
    exact w.le
  have v := shrink p q e ((a.sub b).twist D) k
  have eq : avg j U (fun y => signal D y * (h y-i y)) =
      fun x => avg j U (fun y => signal D y*h y) x - avg j U (fun y => signal D y*i y) x := by
    simp only [mul_sub];exact funext (q.sub (a.twist _) (b.twist _))
  rwa [eq] at v

variable {ι : Type} [Fintype ι] [Nonempty ι] {T G : ι → E → ℂ}

omit [Nonempty ι] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E]
  [BorelSpace E] in
theorem rms_sample {μ : Measure E} {t : ι → ℝ}
    (h : ∀ i, RMS μ (fun x => T i x - G i x) (t i)) :
    RMS μ (fun x => sample T x - sample G x) (mix t) := by
  have b := (RMS.total univ (h:=fun i x => T i x - G i x) (k:=t) (fun i _ => h i)).scale
    (Fintype.card ι:ℂ)⁻¹
  simp only [norm_inv,Complex.norm_natCast,sum_sub_distrib,mul_sub] at b
  exact b

theorem step_envelope (p : Ready l U) (u : Twin U U) (K : (E → ℂ) → Prop)
    (v : 0 ≤ t) (w : 0 ≤ b)
    (d : Cap h 1) (d' : Mirror h) (k : K h)
    (e : Cap i 1) (e' : Mirror i) (g : K i)
    (a₀ : t ≤ a)
    (m : RMS (law l U 0) (fun y => i y-a) (8/100*a))
    (z : RMS (law l U 0) (fun y => h y-i y) (b/2+t/4096)) :
    Nearby l U h K (t/2) b := by
  have o := v.trans a₀
  by_cases r : b/2+t/4096 ≤ b
  · obtain ⟨s,y,j⟩ := tight_of p u e e' o (m.mono (by linarith))
    exact ⟨i,s,g,by linarith,j,z.mono r⟩
  have c := z.add m
  simp only [sub_add_sub_cancel] at c
  obtain ⟨s,y,j⟩ := tight_of p u d d' o (c.mono (by linarith))
  exact ⟨h,s,k,by linarith,j,rms_zero _ _ _ w⟩

theorem next_envelope (p : Ready l U) (u : Twin U U) (K : (E → ℂ) → Prop)
    (v : 0 ≤ t) (w : 0 ≤ b)
    (d : Cap h 1) (d' : Mirror h) (k : K h) (z : h = sample T)
    (e : ∀ i, Cap (G i) 1) (e' : ∀ i, Mirror (G i)) (g : K (sample G))
    {m cost : ι → ℝ}
    (y : ∀ i, t ≤ m i)
    (c : ∀ i, RMS (law l U 0) (fun y => G i y - m i) (8/100*m i))
    (j : ∀ i, RMS (law l U 0) (fun y => T i y - G i y) (cost i))
    (a₀ : mix cost ≤ b/2+t/4096) :
    Nearby l U h K (t/2) b := by
  have a := sample_rms (T:=G) (m:=m) (b:=fun i => 8/100*m i) c (μ:=law l U 0)
  change RMS _ (fun x => sample G x - (mix m : ℂ)) (mix fun i => 8/100*m i) at a
  rw [mix_mul] at a
  refine step_envelope p u K v w d d' k (sample_cap e) (sample_mirror e') g (le_mix y) a ?_
  rw [z]
  exact (rms_sample j).mono a₀

end Drum
end HH
