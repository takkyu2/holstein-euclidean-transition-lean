module

public import Holstein.SheetBinary
public import Holstein.ChargeWindow

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
variable (p : Panel d N L a S v)


theorem solid (p : Panel d N L false S v) (x y : Sites d L) :
    6/25 ≤ Z8.charged S.m S.t S.time (Z8.field S.m S.t (atU S v)) x y S.K := by
  by_cases e : x = y
  · subst y
    let i : Fin d := ⟨0,by linarith [p.lo]⟩
    have h : x ≠ x + Period.shift i := by
      simpa [Period.shift,eq_comm] using Z8.delta_ne (L:=L) p.sizeL i true
    refine le_trans ?_ (diagonal _ _ _ x (x+Period.shift i))
    linarith [firm p (confidence p) h]
  exact le_trans (by norm_num) (firm p (confidence p) e)

open Z8

theorem outer_charge {m : ℕ} [NeZero m] {c t k : ℝ} (u : Atlas.Covers d m c t k false)
    (a : 2 ≤ d) (b : d ≤ 3) (g : 0 < t) (j : 1 ≤ beta c m t) :
    ChargeAt d m c t k := by
  obtain ⟨o,R,w,rfl,h,z,rfl⟩ := u
  refine Eventually.of_forall fun n x y => ?_
  have l := staggered_limit (t:=t) (m:=m) (phase_shape n).1 j x y (μ:=field m t (R.h m + w/Atlas.scale R m))
  refine ⟨l,ge_of_tendsto l ?_⟩
  filter_upwards [z] with K p
  let S : Trial o := ⟨R,m,K,t⟩
  have : NeZero S.m := inferInstanceAs (NeZero m)
  have q : Panel d (2*(m+1)+1) (phaseIndex n+3) false S w :=
    ⟨a,b,(phase_shape n).1,(phase_shape n).2,by dsimp [S];omega,g,h,p.1⟩
  have s := solid q x y
  rw [Period.clock] at s
  exact s

end Sheet
end HH
