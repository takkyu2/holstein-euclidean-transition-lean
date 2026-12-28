module

public import Holstein.BendTime
public import Holstein.ReverseDial
public import Holstein.ShardAnalytic

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)


open Period
variable {N : ℕ} (x : V → Tri.Spin N) (w : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem angle :
    Shard.tone S (Tri.rewind ∘ x) w =
    Marks.rotate (Tri.centre N) ∘ (Join.mirror ∘ Shard.tone S x w) := by
  funext i
  simp only [Shard.tone,Function.comp_apply,styleU,style,Tri.angle_rev,Marks.rotate,
    Join.mirror,map_div₀,Complex.conj_ofReal]
  rfl

theorem rewind :
    entry S g (-q) (Shard.tone S (Tri.rewind ∘ x) w) =
      entry S g q (Shard.tone S x w) := by
  rw [angle,uniform]
  exact reversal _ _ _ _ (v:=w / slope S.D) fun i => by simp [Shard.tone,styleU,style]

theorem bare :
    Sew.read S g (Shard.tone S (Tri.rewind ∘ x) w) =
      Sew.read S g (Shard.tone S x w) := by
  simpa only [neg_zero,idle] using rewind S g 0 x w

theorem road (D : Book ρ₀) (x y : Tri.Spin N) :
    roadW D (Tri.rewind x) (Tri.rewind y) = roadW D x y := by
  simp only [roadW,Tri.both_rev,Bridge.leading,Real.cos_neg]
  rfl

end Bend
end HH
