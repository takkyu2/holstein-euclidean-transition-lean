module

public import Holstein.DrumPath
public import Holstein.KeelOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge HH.Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {m N L : ℕ} [NeZero m] [NeZero L] [NeZero N]
    {j : 2 ≤ 3} {u v c t k : ℝ} {R : Book ρ₀} {D : Junction}
open Z8
open scoped Classical

open Keel

def lowerPair (m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ x y : Z8.Box 2 (phaseIndex n+3), 10000 ≤ sep x y →
    (exp (-2)/6)^2 * (depth (sep x y)/8) ≤ pairing m t (beta c m t) (field m t k) x y

theorem along (g : 0 < t) (b : 1 ≤ beta R.c m t) (r : winter R.c)
    (w : ∀ᶠ n in atTop, ∀ᶠ K in atTop,
      ∃ P : Wall.Dist (Tri.Config 2 N (phaseIndex n+3)),
        Stable j N (phaseIndex n+3) ⟨R,m,K,t⟩ v P ∧ SparsePath ρ₀ P) :
    lowerPair m R.c t (R.h m + v/Atlas.scale R m) := by
  filter_upwards [w] with n a x y l
  refine ge_of_tendsto (pairing_limit (phase_shape n).1 b x y) ?_
  filter_upwards [a] with K i
  obtain ⟨P,z,u⟩ := i
  have p := bare_bound z (winter.enough R r) u g x y l
  rw [Period.clock] at p
  exact p

theorem outside (w : Atlas.Covers 2 m c t k true) (g : 0 < t)
    (b : 1 ≤ beta c m t) (f : Frost c) (r : winter c) : lowerPair m c t k := by
  obtain ⟨o,R,v,rfl,h,y,rfl⟩ := w
  refine along (j:=by decide) (N:=2*(m+1)+1) g b r (Eventually.of_forall fun n => ?_)
  filter_upwards [y] with K z
  have q : Sheet.Panel 2 (2*(m+1)+1) (phaseIndex n+3) true ⟨R,m,K,t⟩ v :=
    ⟨le_rfl,by decide,(phase_shape n).1,(phase_shape n).2,by simp,g,h,z.1⟩
  exact ⟨_,panel q f z.2,backdrop q⟩

theorem inside_region (w : Crossing 2 m t D u) (q : u < v) (g : v ∈ zone (32*D.c))
    (f : Frost D.c) (a : Atlas.Sharp D m t) (r : winter D.c) :
    lowerPair m D.c t (tuned D m v) := by
  refine along (R:=D) (v:=v) (j:=w.high) (N:=2*(m+1)+1) w.hop w.cold r ?_
  filter_upwards [w.diagram q.ne' g (N:=2*(m+1)+1) (by omega)] with n z
  filter_upwards [z.2,a] with K x y
  obtain ⟨_,s,i,t₀⟩ := x
  exact ⟨_,center s.toDiagram i w.ratio w.low w.large (phase_shape n).1 (phase_shape n).2
    (by simp) w.hop y.2 f w.in_zone g q t₀,
    window_path s w.large (phase_shape n).1 w.in_zone g q t₀ z.1⟩

theorem lower_pair (w : Wide 2 m t D u) (f : Frost D.c) (a : Atlas.Sharp D m t)
    (r : winter D.c) (e : k ∈ Atlas.area) (l : tuned D m u < k) :
    lowerPair m D.c t k := by
  rcases w.right k e l with ⟨v,g,rfl,q⟩|s
  · exact inside_region w.toCrossing q g f a r
  exact outside s w.hop w.cold f r

end Drum
end HH
