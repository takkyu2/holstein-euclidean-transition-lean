module

public import Holstein.WardRoad

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Bend


def push (d L m : ℕ) [NeZero L] :
    (Roads d L → ℝ) →L[ℝ] (Edge (Z8.Index d m L) → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => Bend.attach F m
    map_add' := by
      intro F G
      ext e
      have p (x y : Sites d L) : oneWay (F+G) x y = oneWay F x y+oneWay G x y := by
        rw [oneWay,oneWay,oneWay,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by split <;> simp
      simp only [Bend.attach,Bend.link,p,Pi.add_apply];ring
    map_smul' := by
      intro s F
      ext e
      have p (x y : Sites d L) : oneWay (s • F) x y = s * oneWay F x y := by
        rw [oneWay,oneWay,Finset.mul_sum]
        exact sum_congr rfl fun i _ => by split <;> simp
      simp only [Bend.attach,Bend.link,p,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub] }

end Ward
end HH
