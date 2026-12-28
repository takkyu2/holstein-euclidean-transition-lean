module

public import Holstein.LensPhysical
public import Holstein.UnionCell
public import Holstein.WideChart

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
open Z8 Wall.Model
variable {d N L m : ℕ} [NeZero L] [NeZero m] {ρ₀ : Option Bool} {a : Bool}
    {c t β μ k u v : ℝ} {D : Junction}
    {M : Op (Site (Index d m L))}

def Tracked (d m : ℕ) [NeZero m] (a : Bool) (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ M, ResolvesPair d m (phaseIndex n+3) t (beta c m t) (field m t k) M →
    ∀ i j, i ≠ j → tight a t i j M

theorem remove (R : Book ρ₀) (h : ∀ᶠ K in atTop,
    ∃ b P, Law (N:=2*(m+1)+1) (L:=L) (d:=d) a (⟨R,m,K,t⟩ : Trial ρ₀) v b P)
    (z : ResolvesPair d m L t (beta R.c m t) (field m t (R.h m + v/Atlas.scale R m)) M)
    (i j : Sites d L) (e : i ≠ j) : tight a t i j M := by
  choose U f using fun K => exists_frame K (wire d m L) t
  intro x y s r
  have w := z U f
  have q := w (leg i x) (leg j y)
  let B := beta R.c m t
  let u := field m t (R.h m + v/Atlas.scale R m)
  have k : Tendsto (fun K => if a then hotCorrelation (wire d m L) t B u (U K)
      true (leg i s) (leg j r) else 0) atTop (𝓝 (if a then M (leg i s) (leg j r) else 0)) := by
    cases a
    · exact tendsto_const_nhds
    exact w _ _
  refine le_of_tendsto (q.sub k).abs ?_
  filter_upwards [h] with K g
  obtain ⟨b,P,l⟩ := g
  have o := site_control l e (f K)
  rw [Period.clock] at o
  exact o x y s r

omit [NeZero L] in
theorem exterior (u : Atlas.Covers d m c t k a) (l : 2 ≤ d) (b : d ≤ 3) (g : 0 < t) :
    Tracked d m a c t k := by
  obtain ⟨o,R,v,rfl,h,z,rfl⟩ := u
  refine Eventually.of_forall fun n _ p => remove R ?_ p
  filter_upwards [z] with K y
  have q : Sheet.Panel d (2*(m+1)+1) (phaseIndex n+3) a ⟨R,m,K,t⟩ v :=
    ⟨l,b,(phase_shape n).1,(phase_shape n).2,by simp,g,h,y.1⟩
  exact ⟨_,_,outside q⟩

end Lens
end HH
