module

public import Holstein.AtlasBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


def Thick (d : ℕ) (a : Bool) (c : ℝ) (m : ℕ) (t k : ℝ) :=
  ∃ R : Junction, R.c = c ∧ Bias d a R ∧ |mark R m k| ≤ 3 ∧ Sharp R m t

theorem band (b : 1000000 ≤ D.c) (r : D.r = Ratio d D.c D.x D.y D.s) (A : ℝ) (a : Bool) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, turn a (mark D m k) ∈ Set.Icc (2500*D.c) A →
      Thick d a D.c m t k := by
  have e : ∀ᶠ m in atTop, ∀ y ∈ Set.Icc (2500*D.c) A,
      Select d a D.c m (cursor D (turn a y) m) :=
    Relay.compact_eventually isCompact_Icc (fun _ j => single_slide b r j.1 a)
  filter_upwards [e,eventually_gt_atTop 0] with m y h
  let : NeZero m := ⟨h.ne'⟩
  have f : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ Set.Icc (2500*D.c) A,
      Thick d a D.c m t (cursor D (turn a z) m) := by
    refine Relay.compact_eventually isCompact_Icc ?_
    intro z g
    obtain ⟨R,p,q,l,j⟩ := y z g
    have u : Continuous (fun i => |mark R m (cursor D (turn a i) m)|) := by
      apply Continuous.abs
      apply (mark_cont R m).comp
      unfold cursor tunedField turn
      split <;> fun_prop
    have o := u.continuousAt.tendsto.eventually_lt_const (show |mark R m
      (cursor D (turn a z) m)| < 3 by linarith)
    filter_upwards [j.prod_mk o] with w k
    exact ⟨R,p,q,k.2.le,k.1⟩
  filter_upwards [f] with t z k l
  have j := z _ l
  rw [show cursor D (turn a (turn a (mark D m k))) m = k from restore D m a k] at j
  exact j

theorem exterior (b : 1000000 ≤ D.c) (r : D.r = Ratio d D.c D.x D.y D.s) (a : Bool) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k ∈ area, 2500*D.c ≤ turn a (mark D m k) →
      SingleAt a D.c m t k ∨ Thick d a D.c m t k := by
  obtain ⟨A,j⟩ := single_region b a
  filter_upwards [j,band b r A a] with m p q
  filter_upwards [p,q] with t x y k g h
  rcases le_total A (turn a (mark D m k)) with z|z
  · exact Or.inl (x k ⟨g,z⟩)
  exact Or.inr (y k ⟨h,z⟩)

end Atlas
end HH
