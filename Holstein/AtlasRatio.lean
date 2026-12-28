module

public import Holstein.AtlasSlide

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


def Slide (D : Junction) (v : ℝ) (h : ℕ → ℝ) :=
  ∀ᶠ m in atTop, h m ∈ Set.Icc (cursor D (v-1) m) (cursor D (v+1) m)

theorem choose_slide (D : Junction) (v : ℝ) :
    ∃ h, Slide D v h ∧ Center D.c D.H (exp v * D.r) h := by
  obtain ⟨N,y⟩ := eventually_atTop.mp (bracket D v)
  choose! h k e using y
  have p : Slide D v h := (eventually_ge_atTop N).mono k
  have q (u : ℝ) : Tendsto (cursor D u) atTop (𝓝 D.H) :=
    tilt_near D.meet D.center (tendsto_const_nhds (x:=u))
  refine ⟨h,p,tendsto_of_tendsto_of_tendsto_of_le_of_le' (q (v-1)) (q (v+1))
    (p.mono fun _ i => i.1) (p.mono fun _ i => i.2),?_⟩
  filter_upwards [eventually_ge_atTop N] with m l
  have z := e m l
  have a : wp (Fin m) D.c (h m) = Pweight (exp v * D.r) := by
    rw [total_color] at z
    have r := D.pos
    have u : Sweight (exp v * D.r) = 1 - 2 * Pweight (exp v * D.r) := by
      rw [Sweight,Pweight]; field_simp; ring
    linarith
  exact ⟨a,(balanced ..).trans a,z⟩

theorem rescale (j : Slide D v h) :
    ∀ᶠ m in atTop, |mark D m (h m) - v| ≤ 1 := by
  filter_upwards [j,eventually_gt_atTop 0] with m p g
  let : NeZero m := ⟨g.ne'⟩
  have e : Monotone (mark D m) := fun _ _ h =>
    mul_le_mul_of_nonneg_right (sub_le_sub_right h _) (gt D m).le
  have l := e p.1
  have r := e p.2
  rw [mark_cursor] at l r
  rw [abs_le]
  constructor <;> linarith

end Atlas
end HH
