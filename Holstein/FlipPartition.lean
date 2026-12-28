module

public import Holstein.FlipSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {α β γ : Type} {g : β → α → α} {P : α → Prop}
    {p : List β} {f h : α → ℝ≥0∞} {a : α}

theorem orbit_integral (u : ∀ i, Function.Involutive (g i))
    (S : Set α) (v : ∀ i ∈ p, ∀ x ∈ S, g i x ∈ S) (f : α → ℝ≥0∞) :
    (∑' x : S, orbit g p f x) = 2^p.length * ∑' x : S, f x := by
  induction p with
  | nil => simp [orbit]
  | cons i p ih =>
    let m : S → S := fun x => ⟨g i x,v _ List.mem_cons_self _ x.property⟩
    have r : Function.Involutive m := fun x => Subtype.ext (u _ _)
    have a : (∑' x : S, orbit g p f (g i x)) = ∑' x : S, orbit g p f x :=
      (r.toPerm m).tsum_eq (fun x => orbit g p f x)
    simp only [orbit,tsum_add,a,List.length_cons]
    rw [ih (fun _ e => v _ (List.mem_cons_of_mem _ e)),pow_succ',mul_assoc,two_mul]

theorem aggregate (u : ∀ i, Function.Involutive (g i)) (W : α → List β)
    (v : ∀ x, ∀ i ∈ W x, W (g i x) = W x)
    (e : ∀ x, orbit g (W x) f x ≤ orbit g (W x) h x) :
    (∑' x, f x) ≤ ∑' x, h x := by
  rw [← tsum_fiberwise f W,← tsum_fiberwise h W]
  refine tsum_le_tsum fun p => ?_
  let S := W ⁻¹' ({p} : Set (List β))
  have t : ∀ i ∈ p, ∀ x ∈ S, g i x ∈ S := by
    intro i m x r
    change W x = p at r
    exact (v x i (r.symm ▸ m)).trans r
  refine (ENNReal.mul_le_mul_iff_right (pow_ne_zero p.length (by norm_num : (2:ℝ≥0∞) ≠ 0))
    (ENNReal.pow_ne_top (by norm_num))).mp ?_
  rw [← orbit_integral u S t,← orbit_integral u S t]
  refine tsum_le_tsum fun x => ?_
  have a := e x
  rwa [show W x = p from x.property] at a

end Flip
end HH
