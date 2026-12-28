module

public import Holstein.KeelAtlas
public import Holstein.KeelCenter
public import Holstein.CrossDiagram
public import Holstein.WideWeak

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d m N L : ℕ} [NeZero m] [NeZero L] [NeZero N]
    {j : d ≤ 3} {u v c t k : ℝ} {R : Book ρ₀} {D : Junction}
open Z8
open scoped Classical

def High (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  0 < t ∧ 1 ≤ beta c m t ∧ ∃ j : d ≤ 3, ∃ o : Option Bool, ∃ R : Book o,
    ∃ v : ℝ, R.c = c ∧ k = R.h m + v/Atlas.scale R m ∧
      ∀ᶠ n in atTop, ∀ᶠ K in atTop, ∃ P : Wall.Dist (Tri.Config d (2*(m+1)+1) (phaseIndex n+3)),
        Stable j (2*(m+1)+1) (phaseIndex n+3) ⟨R,m,K,t⟩ v P

theorem outer (w : Atlas.Covers d m c t k true) (a : 2 ≤ d) (j : d ≤ 3)
    (g : 0 < t) (b : 1 ≤ beta c m t) (f : Frost c) : High d m c t k := by
  obtain ⟨o,R,v,rfl,h,y,rfl⟩ := w
  refine ⟨g,b,j,o,R,v,rfl,rfl,Eventually.of_forall fun n => ?_⟩
  filter_upwards [y] with K z
  have q : Sheet.Panel d (2*(m+1)+1) (phaseIndex n+3) true ⟨R,m,K,t⟩ v :=
    ⟨a,j,(phase_shape n).1,(phase_shape n).2,by simp,g,h,z.1⟩
  exact ⟨_,panel q f z.2⟩

theorem inner_region (w : Crossing d m t D u) (q : u < v) (g : v ∈ zone (32*D.c))
    (f : Frost D.c) (a : Atlas.Sharp D m t) : High d m D.c t (tuned D m v) := by
  refine ⟨w.hop,w.cold,w.high,none,D,v,rfl,rfl,?_⟩
  filter_upwards [w.diagram q.ne' g (N:=2*(m+1)+1) (by omega)] with n z
  filter_upwards [z.2,a] with K x y
  obtain ⟨_,u,i,r⟩ := x
  exact ⟨_,center u.toDiagram i w.ratio w.low w.large (phase_shape n).1 (phase_shape n).2
    (by simp) w.hop y.2 f w.in_zone g q r⟩

theorem high (w : Wide d m t D u) (f : Frost D.c) (a : Atlas.Sharp D m t)
    (e : k ∈ Atlas.area) (l : tuned D m u < k) : High d m D.c t k := by
  rcases w.right k e l with ⟨v,g,rfl,q⟩|s
  · exact inner_region w.toCrossing q g f a
  exact outer s w.low w.high w.hop w.cold f

end Keel
end HH
