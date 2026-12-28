module

public import Holstein.RayBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

def Strip (t : ℝ) (f : ℂ → ℂ) :=
  Differentiable ℂ f ∧ ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ t → ‖f z‖ ≤ R

variable {t : ℝ} {f g : ℂ → ℂ}

theorem Strip.mul (a : Strip t f) (b : Strip t g) : Strip t (fun z => f z * g z) := by
  obtain ⟨a,x,u⟩ := a
  obtain ⟨b,y,v⟩ := b
  refine ⟨a.mul b, x*y,fun z h l => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (u z h l) (v z h l) (norm_nonneg _) ((norm_nonneg _).trans (u z h l))

theorem Strip.sum {I : Type} [Fintype I] {a : I → ℂ → ℂ} (h : ∀ i, Strip t (a i)) :
    Strip t (fun z => ∑ i, a i z) := by
  choose M p using fun i => (h i).2
  refine ⟨Differentiable.fun_sum (fun i _ => (h i).1),∑ i, M i,fun z u v => ?_⟩
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ => p i z u v)

theorem const_strip (t : ℝ) (w : ℂ) : Strip t (fun _ => w) :=
  ⟨differentiable_const _,‖w‖,fun _ _ _ => le_rfl⟩

theorem Strip.flip (a : Strip t f) : Strip t (fun z => f (t-z)) := by
  obtain ⟨a,x,p⟩ := a
  refine ⟨a.comp ((differentiable_const _).sub differentiable_id),x,fun z h l => ?_⟩
  apply p
  · simpa using sub_nonneg.mpr l
  · simpa using sub_le_self t h

theorem Strip.max (a : Strip t f) {C r : ℝ} (hr : 0 ≤ r) (hu : r ≤ t)
    (x : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ C) (y : ∀ z : ℂ, z.re = t → ‖f z‖ ≤ C) :
    ‖f r‖ ≤ C := by
  rcases (hr.trans hu).eq_or_lt with h|h
  · exact x _ ((Complex.ofReal_re _).trans (le_antisymm (hu.trans h.ge) hr))
  refine PhragmenLindelof.vertical_strip a.1.diffContOnCl ?_ x y hr hu
  obtain ⟨B,p⟩ := a.2
  refine ⟨0,by positivity,0,Asymptotics.IsBigO.of_bound B ?_⟩
  rw [eventually_inf_principal]
  exact Eventually.of_forall fun z hz => by
    have e : 0 < z.re ∧ z.re < t := hz
    simpa using p z e.1.le e.2.le

theorem exp_strip (t a : ℝ) : Strip t (fun z => Complex.exp (-z * a)) := by
  refine ⟨(differentiable_id.neg.mul_const _).cexp,exp (t*|a|),fun z h l => ?_⟩
  rw [ray_norm,Real.exp_le_exp]
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_neg,abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_right l (abs_nonneg _))

end Word
end HH
