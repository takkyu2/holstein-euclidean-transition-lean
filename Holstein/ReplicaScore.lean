module

public import Holstein.ReplicaTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Replica

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bridge Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (p : G → V) (q : G → W)
variable (D : Book ρ₀) (z : V → Sew.Tag) (w : W → Sew.Tag)


def gain (D : Book ρ₀) (b : Bool) (x y : Sew.Tag) :=
  sideEnergy (peak D x.color).2 (transform b (peak D y.color)).1 D.c
    (azimuth b x.angle y.angle) +
  sideEnergy (peak D x.color).1 (transform b (peak D y.color)).2 D.c
    (azimuth b x.angle y.angle)

def price (D : Book ρ₀) (g : E → V × V) (z : V → Sew.Tag) :=
  ∑ i, gain D true (z (g i).1) (z (g i).2)

def echoPrice (D : Book ρ₀) (p : G → V) (q : G → W) (z : V → Sew.Tag) (w : W → Sew.Tag) :=
  ∑ j, repeats p q j * gain D false (z (p j)) (w (q j))

theorem fee (x y : Sew.Tag) :
    gain D true x y = leading D.c D.x D.y D.s (x.angle-y.angle) (Port.face ρ₀ x.color) (Port.face ρ₀ y.color) := by
  have h := Z11 D.c D.x D.y D.s (x.angle-y.angle) (Port.face ρ₀ x.color) (Port.face ρ₀ y.color)
  rw [two_orientations,Complex.ofReal_inj] at h
  exact h

theorem swap (x y : Sew.Tag) : gain D true x y = gain D true y x := by
  rw [fee,fee]
  have h : cos (x.angle-y.angle) = cos (y.angle-x.angle) := by rw [cos_sub,cos_sub];ring
  cases a : Port.face ρ₀ x.color <;> cases b : Port.face ρ₀ y.color <;> simp [Bridge.leading,h]

omit [Fintype V] [DecidableEq V] in
theorem normal {a : Layout V} {g : E → Arc V} (s : straight g a) :
    ∑ i, edgePay D (Sew.Tag.color ∘ z) (Sew.Tag.angle ∘ z) (g i) =
      price D (Sew.ends g) z := by
  refine sum_congr rfl fun i _ => ?_
  rw [edgePay,(s i).1,(s i).2.1,one_pow,one_mul]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem cost_blocks (g : E → V × V) (k : F → W × W) :
    price D (blocks g k) (Sum.elim z w) = price D g z + price D k w := by
  rw [price,Fintype.sum_sum_type];rfl

theorem doubled  {a : Layout V} {b : Layout W} {g : E → Arc V} {k : F → Arc W}
    (h : straight g a) (r : straight k b) :
    ideal D (curves (banked g k) (copies p q))
        (Sew.Tag.color ∘ Sum.elim z w) (Sew.Tag.angle ∘ Sum.elim z w) =
    (exp (price D (Sew.ends g) z + price D (Sew.ends k) w + echoPrice D p q z w) : ℝ) := by
  rw [Relay.ideal,Fintype.sum_sum_type]
  congr 2
  apply congrArg₂ (· + ·)
  · exact (normal D (Sum.elim z w) (ordered h r)).trans
      ((congrArg (fun f => price D f (Sum.elim z w)) (both_ends g k)).trans (cost_blocks ..))
  exact collect_twice p q fun i => gain D false (z i.1) (w i.2)

end Replica
end HH
