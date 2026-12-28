module

public import Holstein.AtlasUniform

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


def cursor (D : Junction) (v : ℝ) (m : ℕ) :=
  tunedField (Fin m) D.c (D.h m) (jump D.x D.y D.s) v

theorem mark_cursor (D : Junction) (m : ℕ) [NeZero m] (v : ℝ) :
    mark D m (cursor D v m) = v := by
  change (D.h m + v / scale D m - D.h m) * scale D m = v
  rw [add_sub_cancel_left,div_mul_cancel₀ _ (gt D m).ne']

theorem slide (D : Junction) (v : ℝ) :
    Tendsto (fun n => ws (Fin n) D.c (cursor D v n)) atTop (𝓝 (Sweight (exp v * D.r))) := by
  have t := shift_center D.meet D.center D.pos
    (tendsto_const_nhds (x:=v)) super_cont
  obtain ⟨_,_,l,_,_,r⟩ := endpoints D.meet.gap
  rw [tiltedValue,l,r,(plane_color _).2.2,zero_add,zero_add,mul_one,add_comm 2] at t
  exact t

theorem rises (D : Junction) : StrictMono (fun v => Sweight (exp v * D.r)) := by
  intro v w h
  have p := D.pos
  have t := mul_lt_mul_of_pos_right (exp_lt_exp.mpr h) p
  unfold Sweight
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem bracket (D : Junction) (v : ℝ) :
    ∀ᶠ m in atTop, ∃ k, k ∈ Set.Icc (cursor D (v-1) m) (cursor D (v+1) m) ∧
      ws (Fin m) D.c k = Sweight (exp v * D.r) := by
  have a := (slide D (v-1)).eventually_lt_const (rises D (by linarith : v-1 < v))
  have b := (slide D (v+1)).eventually_const_lt (rises D (by linarith : v < v+1))
  filter_upwards [a,b,eventually_gt_atTop 0] with m l r e
  let : NeZero m := ⟨e.ne'⟩
  have f : cursor D (v-1) m ≤ cursor D (v+1) m :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (gt D m).le)
  have g : Continuous (ws (Fin m) D.c) := observe_cont _ _ _
  exact intermediate_value_Icc f g.continuousOn ⟨l.le,r.le⟩

end Atlas
end HH
