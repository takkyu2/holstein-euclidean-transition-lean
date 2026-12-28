module

public import Holstein.CornerDensity

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro
variable {d m : ℕ} [NeZero m] {c t u x y : ℝ}

theorem measures (D : Junction) (hc : 1000000 ≤ D.c) (h : 1 ≤ beta D.c m t)
    {k : ℝ} (w : DensityStep d m D.c t (field m t k) (zc D.x D.y) D.s.1) :
    CornerAt d m D.c t k (zc D.x D.y) D.s.1 := by
  obtain ⟨x,y,l,r,n,_,a,b,s,f,g⟩ := w
  refine ⟨bulk d m t _,thermodynamic_limit _ _ h _,convex _ _ h _,even _ _ h _,
    fun i => half d m (show 3 ≤ i+3 by omega) t h,1+x,1+y,quant D hc n a b s,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using l
  · simpa using r
  · intro ε p
    filter_upwards [left_read d m t h l (sub_lt_self x p) (lt_add_of_pos_right x p)] with z i
    filter_upwards [i] with j q
    exact abs_lt.mpr ⟨by linarith only [q.1],by linarith only [q.2]⟩
  · intro ε p
    filter_upwards [right_read d m t h r (sub_lt_self y p) (lt_add_of_pos_right y p)] with z i
    filter_upwards [i] with j q
    exact abs_lt.mpr ⟨by linarith only [q.1],by linarith only [q.2]⟩
  · intro i j
    filter_upwards [f i j] with a e
    linarith only [e]
  · intro i j
    filter_upwards [g i j] with a e
    linarith only [e]
  exact fun _ p _ e => maxwell h l r p e

end Z8
end HH
