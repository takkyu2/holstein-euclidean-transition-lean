module

public import Holstein.SheetDecay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}

open Z8

theorem outer_pair {m : ℕ} [NeZero m] {c t k : ℝ} (u : Atlas.Covers d m c t k false)
    (a : 2 ≤ d) (b : d ≤ 3) (g : 0 < t) (j : 1 ≤ beta c m t) :
    ShortPair d m c t k := by
  obtain ⟨o,R,w,rfl,h,z,rfl⟩ := u
  refine Eventually.of_forall fun n x y => ?_
  have l := pairing_limit (t:=t) (m:=m) (phase_shape n).1 j x y (μ:=field m t (R.h m + w/Atlas.scale R m))
  refine ⟨l,le_of_tendsto l.abs ?_⟩
  filter_upwards [z] with K p
  let S : Trial o := ⟨R,m,K,t⟩
  have : NeZero S.m := inferInstanceAs (NeZero m)
  have q : Panel d (2*(m+1)+1) (phaseIndex n+3) false S w :=
    ⟨a,b,(phase_shape n).1,(phase_shape n).2,by dsimp [S];omega,g,h,p.1⟩
  have s := low q x y
  rw [Period.clock] at s
  exact s

theorem outer_stagger {m : ℕ} [NeZero m] {c t k : ℝ} (u : Atlas.Covers d m c t k true)
    (a : 2 ≤ d) (b : d ≤ 3) (g : 0 < t) (j : 1 ≤ beta c m t) :
    ShortCharge d m c t k := by
  obtain ⟨o,R,w,rfl,h,z,rfl⟩ := u
  refine Eventually.of_forall fun n x y => ?_
  have l := staggered_limit (t:=t) (m:=m) (phase_shape n).1 j x y (μ:=field m t (R.h m + w/Atlas.scale R m))
  refine ⟨l,fun e => le_of_tendsto l.abs ?_⟩
  filter_upwards [z] with K p
  let S : Trial o := ⟨R,m,K,t⟩
  have : NeZero S.m := inferInstanceAs (NeZero m)
  have q : Panel d (2*(m+1)+1) (phaseIndex n+3) true S w :=
    ⟨a,b,(phase_shape n).1,(phase_shape n).2,by dsimp [S];omega,g,h,p.1⟩
  have s := high q e
  rw [Period.clock] at s
  exact s.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

end Sheet
end HH
