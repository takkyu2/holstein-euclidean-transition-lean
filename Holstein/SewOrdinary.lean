module

public import Holstein.SewArray

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}
variable {E F : Type} [Fintype E] [Fintype F]


variable {o : Layout V} {g : E → Arc V}

omit [Fintype E] in
theorem within_cell (R : Trial ρ₀) (a : straight g o) (v : V) (e : Edge (Fin R.m)) :
    localHop R.K (Relay.wire R.m g (.inl (v,e))) (routes R.m a (.inl (v,e))) =
      hopMode R.K (order o R.m) (v,left e) (v,right e) := by
  simp only [routes,Relay.wire]
  rw [hop_along R.K _ (inside v e) rfl]
  exact one_smul ℝ _

omit [Fintype E] in
theorem between_cells (R : Trial ρ₀) (a : straight g o) (i : E) (b : Bool) (j : Fin R.m) :
    localHop R.K (Relay.wire R.m g (.inr (i,b,j))) (routes R.m a (.inr (i,b,j))) =
      hopMode R.K (order o R.m) ((g i).src,b,j) ((g i).dst,!b,j) := by
  simp only [routes,Relay.wire]
  rw [hop_along R.K _ (crossing (g i) b j) (a i).1]
  simp only [Relay.crossing,(a i).1,(a i).2.1,one_smul,chip,↓reduceIte]

theorem joined (R : Trial ρ₀) (a : straight g o) :
    network R.K (Relay.wire R.m g) (routes R.m a) = flow R (ends g) (order o R.m) := by
  rw [network,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type (α₁:=V) (α₂:=Edge (Fin R.m)),Fintype.sum_prod_type (α₁:=E),
    Fintype.sum_prod_type (α₁:=Bool) (α₂:=Fin R.m),within_cell R a,between_cells R a]
  rfl

theorem direct_read (R : Trial ρ₀) (a : straight g o) (z : V → Tag) :
    read R (ends g) z =
      rawTrace R.m R.K R.D g (routes R.m a) (Tag.color ∘ z) (Tag.tilt ∘ z)
        (Tag.angle ∘ z) R.t (Tag.selected R.m ∘ z) := by
  rw [reading R _ _ (order o R.m),rawTrace,Transition.ham,joined R a]
  rfl

end Sew
end HH
