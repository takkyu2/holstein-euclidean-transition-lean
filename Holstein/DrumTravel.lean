module

public import Holstein.SpreadWalk
public import Holstein.TrunkRamp
public import Holstein.DrumContract

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}

open Loop

theorem offset (x y : Sites 2 L) : sep (x+y) x = sep y 0 := by
  simp [sep]

theorem parallel (x y z : Sites 2 L) : sep (x+z) (y+z) = sep x y := by
  simp [sep]

theorem from_origin (x y : Sites 2 L) : sep (x-y) 0 = sep x y := by simp [sep]

theorem cube_size (b : 2*r < L) (z : Sites 2 L) :
    (cube z r).card = (2*r+1)^2 := by
  refine le_antisymm (cube_card ..) ?_
  let g (u : Fin 2 → Fin (2*r+1)) : Sites 2 L :=
    fun i => Loop.lower z r i + (u i).val • 1
  have e (u i) : Loop.pos (Loop.lower z r) i (g u) = (u i).val := by
    simp only [g,Loop.pos,add_sub_cancel_left,cyclic_val,Nat.mod_eq_of_lt (by omega : (u i).val<L)]
  have h (u) : g u ∈ cube z r := in_cube.mpr ((start_ball b).mp fun i => by
    rw [e];omega)
  have j : Function.Injective (fun u => (⟨g u,h u⟩ : ↥(cube z r))) := by
    intro p q t
    have y : g p = g q := congrArg Subtype.val t
    exact funext fun i => Fin.ext (by rw [← e p i,← e q i,y])
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective _ j

def travel (f : Sites 2 L → ℝ) (z : Sites 2 L) (r : ℕ) (v : Sites 2 L) :
    EuclideanSpace ℝ ↥(cube z r) := WithLp.toLp 2 fun x => f (x.val + v)

omit [NeZero L] in
theorem travel_sq (f : Sites 2 L → ℝ) (z : Sites 2 L) (r : ℕ) (v w : Sites 2 L) :
    ‖travel f z r v - travel f z r w‖^2 =
      ∑ x ∈ cube z r, (f (x+v) - f (x+w))^2 := by
  simp only [EuclideanSpace.norm_sq_eq,PiLp.sub_apply,travel,
    Real.norm_eq_abs,sq_abs]
  exact Finset.sum_coe_sort (cube z r) (fun x => (f (x+v)-f (x+w))^2)

theorem travel_step (f : Sites 2 L → ℝ) (i : Fin 2) (t : sep v 0 + r ≤ R) :
    ‖travel f z r v - travel f z r (v+Period.shift i)‖ ≤ ‖limitTo (box z R) (grad f)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [travel_sq,part_sq]
  let M (x : Sites 2 L) : Roads 2 L := (x+v,i)
  have p : (cube z r).image M ⊆ box z R := by
    intro e h
    obtain ⟨x,a,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_univ _,(triangle (x+v) x z).trans ?_⟩
    rw [offset];exact (Nat.add_le_add_left (in_cube.mp a) _).trans t
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => sq_nonneg _))
  rw [sum_image (by intro x _ y _ a;exact add_right_cancel (congrArg Prod.fst a : x+v=y+v))]
  simp [M,grad_eval,add_assoc]

end Drum
end HH
