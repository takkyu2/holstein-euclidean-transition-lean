module

public import Holstein.AtlasRatio

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


def Bias (d : ℕ) (a : Bool) (R : Junction) :=
  ∃ u, 2500*R.c ≤ turn a u ∧ R.r = exp u * Ratio d R.c R.x R.y R.s

def Select (d : ℕ) (a : Bool) (c : ℝ) (m : ℕ) (y : ℝ) :=
  ∃ R : Junction, R.c = c ∧ Bias d a R ∧ |mark R m y| ≤ 2 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Sharp R m t

theorem single_slide (b : 1000000 ≤ D.c) (r : D.r = Ratio d D.c D.x D.y D.s)
    (p : 2500*D.c ≤ v) (a : Bool) :
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 v, Select d a D.c z.1 (cursor D (turn a z.2) z.1) := by
  obtain ⟨h,j,q⟩ := choose_slide D (turn a v)
  let R : Junction :=
    ⟨D.c,D.H,D.x,D.y,D.s,exp (turn a v) * D.r,h,D.meet,q,mul_pos (exp_pos _) D.pos⟩
  have w : Bias d a R := ⟨turn a v,by rw [sign_again];exact p,congrArg (_ * ·) r⟩
  have k := (rescale j).and ((Keel.precise R b).and (eventually_gt_atTop 0))
  have l : ∀ᶠ y in 𝓝 v, |turn a y - turn a v| < 1 := by
    have f : Continuous (fun y => |turn a y - turn a v|) := by
      cases a <;> simp only [turn,Bool.false_eq_true,↓reduceIte] <;> fun_prop
    exact f.continuousAt.tendsto.eventually_lt_const (by simp)
  filter_upwards [k.prod_mk l] with z g
  rcases g with ⟨⟨g,i,e⟩,j⟩
  let : NeZero z.1 := ⟨e.ne'⟩
  refine ⟨R,rfl,w,?_,i⟩
  have s : mark R z.1 (cursor D (turn a z.2) z.1) =
      turn a z.2 - mark D z.1 (h z.1) := by
    conv_rhs => lhs;rw [← mark_cursor D z.1 (turn a z.2)]
    simp only [mark,scale,R,Period.slope]
    ring
  rw [s]
  rw [abs_le] at g ⊢
  rw [abs_lt] at j
  constructor <;> linarith

end Atlas
end HH
