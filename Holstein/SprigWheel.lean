module

public import Holstein.SprigStar
public import Holstein.MarksDial

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sprig

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join Period Bend
variable {ρ₀ : Option Bool}
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)

omit [Fintype V] [DecidableEq V] in
theorem full_turn (t : Sew.Tag) (n : ℤ) :
    Port.full S.m S.K S.D t.color t.tilt (t.angle + n • (2*π)) =
      Port.full S.m S.K S.D t.color t.tilt t.angle := by
  have u : Function.Periodic (Port.full S.m S.K S.D t.color t.tilt) (2*π) := by
    intro θ
    rw [two_mul,← add_assoc,Marks.periodic]
  exact u.zsmul n _

theorem shift (n : V → ℤ) :
    Bend.entry S g (fun i => q i + ↑(n (g i).1 • (2*π) - n (g i).2 • (2*π))) z =
      Bend.entry S g q z := by
  rw [gauge S g q z (fun v => n v • (2*π)) _ (fun _ => rfl)]
  have h : Sew.pad S (adjust (fun v => n v • (2*π)) z) = Sew.pad S z := by
    ext i j
    simp only [Marks.each,adjust,Marks.rotate,Sew.Tag.selected,full_turn]
  rw [Bend.entry,h,Bend.entry]

def turns (x : ℝ) := Classical.choose
  (existsUnique_sub_zsmul_mem_Ioc (by positivity : 0 < 2*π) x (-π)).exists

def trim (x : ℝ) := x - turns x • (2*π)

theorem trim_le (x : ℝ) : |trim x| ≤ π := by
  have h := Classical.choose_spec
    (existsUnique_sub_zsmul_mem_Ioc (by positivity : 0 < 2*π) x (-π)).exists
  have v : trim x ∈ Set.Ioc (-π) (-π+2*π) := h
  exact abs_le.mpr ⟨v.1.le,by linarith only [v.2]⟩

theorem trimmed (p : V → ℝ) :
    Bend.entry S g q (adjust p z) = Bend.entry S g q (adjust (trim ∘ p) z) := by
  have e : Sew.pad S (adjust p z) = Sew.pad S (adjust (trim ∘ p) z) := by
    ext i j
    simp only [Marks.each,adjust,Marks.rotate,Sew.Tag.selected,Function.comp_apply,trim,← add_sub_assoc]
    refine prod_congr rfl fun v _ => ?_
    rw [sub_eq_add_neg,← neg_smul]
    rw [show (z v).angle + p v = (Marks.rotate (p v) (z v)).angle from rfl]
    exact congrArg (fun A : COp (Basis (Fin S.m) S.K) =>
      sensor ((z v).selected S.m) S.t A (Period.split S V i v) (Period.split S V j v))
      (full_turn S (Marks.rotate (p v) (z v)) (-(turns (p v)))).symm
  rw [Bend.entry,e,Bend.entry]

end Sprig
end HH
