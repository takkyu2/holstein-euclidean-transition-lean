module

public import Holstein.BundleSeries

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m K : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)


def sites (m : ℕ) (V : Type) := flat V (Site (Fin m)) Bool

def internal (e : Edge (Fin m)) : Link (Site (Fin m)) := ⟨left e,right e,lr e e,true,1⟩

theorem inner_value (v : V) (e : Edge (Fin m)) :
    rel (sites m V) (benefit (inside v e)) = Bundle.slot v (bond e recovery) := by
  have h : bond e recovery = benefit (internal e) :=
    (recover (internal e) rfl rfl).symm
  rw [h]
  simp only [Transition.basis,sites,rel_sum,rel_scale,rel_mul,inside,internal,flat_slot,
    slot_series,slot_smul,slot_mul,coeff]

theorem outer_value (e : Arc V) (b : Bool) (j : Fin m) :
    rel (sites m V) (benefit (crossing e b j)) = ∑ p : Bool, ∑ q : Bool,
      (J * factor e (b,p,q)) • dual e (b,p,q) j := by
  simp only [Transition.basis,sites,rel_sum,rel_scale,rel_mul,crossing,flat_slot,
    at_loc,coeff,dual,Port.unit,partner,factor]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  congr 1
  split <;> ring

theorem cost_between (m : ℕ) (e : Arc V) :
    (∑ b, ∑ j : Fin m, rel (sites m V) (benefit (crossing e b j))) = reward m e := by
  rw [reward,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp only [outer_value,Fintype.sum_prod_type,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

theorem costs (m : ℕ) (g : E → Arc V) :
    rel (sites m V) (∑ i, benefit (wire m g i)) =
      (∑ v : V, Bundle.slot v (∑ e : Edge (Fin m), bond e recovery)) +
      ∑ i, reward m (g i) := by
  rw [rel_sum,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type (α₁:=V) (α₂:=Edge (Fin m)),Fintype.sum_prod_type (α₁:=E),
    Fintype.sum_prod_type (α₁:=Bool) (α₂:=Fin m),wire,inner_value,slot_series,cost_between]

end Relay
end HH
