module

public import Holstein.DrumCenter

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

variable {h i : E → ℂ} {z : ℂ}

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E]

theorem fix_cap (z : ℂ) : Cap (fun _ : E => z) ‖z‖ := ⟨continuous_const,fun _ => le_rfl⟩

theorem Cap.sub (a : Cap h r) (b : Cap i s) : Cap (fun y => h y-i y) (r+s) :=
  ⟨a.cont.sub b.cont,fun y => (norm_sub_le ..).trans (add_le_add (a.le y) (b.le y))⟩

theorem Cap.minus (a : Cap h r) (z : ℂ) : Cap (fun y => h y-z) (r+‖z‖) :=
  a.sub (fix_cap z)

theorem Cap.mul (a : Cap h r) (b : Cap i s) : Cap (fun y => h y*i y) (r*s) :=
  ⟨a.cont.mul b.cont,fun y => by
    rw [norm_mul];exact mul_le_mul (a.le y) (b.le y) (norm_nonneg _) a.nn⟩

end

theorem Cap.rms (a : Cap h r) (p : Ready l U) (x) (t : 0 ≤ s)
    (e : avg l U (fun y => ‖h y‖^2) x ≤ s^2) : RMS (law l U x) h s := by
  have := p.prob x
  exact ⟨t,MemLp.of_bound a.cont.aestronglyMeasurable _ (Eventually.of_forall a.le),e⟩

theorem Cap.trivial (a : Cap h r) (p : Ready l U) (x) : RMS (law l U x) h r :=
  a.rms p x a.nn ((le_abs_self _).trans (a.sq.norm p x))

theorem Cap.jensen (a : Cap h r) (p : Ready l U) (x) :
    ‖avg l U h x‖^2 ≤ avg l U (fun y => ‖h y‖^2) x := by
  have := p.prob x
  have u := p.nonneg (f:=fun y => ‖h y‖^2) (fun _ => sq_nonneg _) x
  have m := (a.rms p x (sqrt_nonneg _) (sq_sqrt u).ge).mean
  exact (pow_le_pow_left₀ (norm_nonneg _) m 2).trans_eq (sq_sqrt u)

theorem Ready.const (p : Ready l U) (z : ℂ) (x) : avg l U (fun _ => z) x = z := by
  have := p.prob x;simp [avg]

theorem Ready.sub (p : Ready l U) (a : Cap h r) (b : Cap i s) (x) :
    avg l U (fun y => h y-i y) x = avg l U h x-avg l U i x :=
  integral_sub (a.int p x) (b.int p x)

theorem Ready.minus (p : Ready l U) (a : Cap h r) (z : ℂ) (x) :
    avg l U (fun y => h y-z) x = avg l U h x-z := by
  rw [p.sub a (fix_cap z),p.const]

theorem shrink (p : Ready l U) (q : Ready j U) (e : l.Perm (o++j))
    (a : Cap h r) (m : RMS (law l U x) h s) :
    RMS (law l U x) (avg j U h) s := by
  refine (a.after q).rms p x m.nn ?_
  have b := integral_mono ((a.after q).sq.int p x) ((a.sq.after q).int p x) (a.jensen q)
  exact b.trans ((tower_real p q e a.sq x).trans_le m.le)

end Drum
end HH
