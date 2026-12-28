module

public import Holstein.WallTwin

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

open Phase

open scoped Classical
variable {X : Type} [Fintype X] {E F G : X → Prop} {p : Dist X}

theorem Dist.either_event (p : Dist X) (h : ∀ x, E x → F x ∨ G x) :
    p.prob E ≤ p.prob F + p.prob G := by
  rw [Dist.prob,Dist.prob,Dist.prob,← p.add]
  apply p.le
  intro x _
  specialize h x
  split_ifs <;> first | norm_num1;done | grind

theorem Dist.odd_average (p : Dist X) (w : X → ℝ) (b : ∀ x, |w x| ≤ 1)
    (F : X → Prop) (T : Equiv.Perm X)
    (a : ∀ x, p.w (T x) = p.w x)
    (h : ∀ x, ¬ F x → w (T x) = -w x) :
    |p.avg w| ≤ p.prob F := by
  have r : p.avg (w ∘ T) = p.avg w :=
    Fintype.sum_equiv T _ _ fun x => by rw [a]; rfl
  have j : (2:ℝ)*p.avg w = p.avg (fun x => w x + w (T x)) := by
    rw [two_mul,← r]
    conv_lhs => lhs;rw [r]
    rw [← p.add];rfl
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  have e : 2*|p.avg w| = |2*p.avg w| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [e,j,Dist.prob,← p.scale,Dist.avg]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (p.nn x)]
  apply mul_le_mul_of_nonneg_left _ (p.nn x)
  dsimp only
  split
  · linarith only [abs_add_le (w x) (w (T x)),b x,b (T x)]
  · next q => simp [h x q]

end Wall
end HH
