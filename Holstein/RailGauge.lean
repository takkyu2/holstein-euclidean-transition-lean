module

public import Holstein.RailGaussian
public import Holstein.RailBlock
public import Holstein.GroveTrio

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk Globe
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

def silent (O : Glow.Field d L → ℝ≥0∞) : AddSubgroup (Glow.Field d L) where
  carrier := {F | F ∈ flat univ ∧ ∀ G, O (G+F) = O G}
  zero_mem' := ⟨(flat univ).zero_mem,by simp⟩
  add_mem' := by
    rintro F G ⟨a,h⟩ ⟨b,g⟩
    exact ⟨(flat univ).add_mem a b,fun H => by rw [← add_assoc,g,h]⟩
  neg_mem' := by
    rintro F ⟨a,h⟩
    exact ⟨(flat univ).neg_mem a,fun G => by simpa using (h (G+ -F)).symm⟩

def periodic (O : Glow.Field d L → ℝ≥0∞) :=
  ∀ f : Sites d L → ℤ, Loop.lift (Loop.Gd f) ∈ silent O

theorem silent_one (h : F ∈ flat univ) : F ∈ silent 1 := ⟨h,fun _ => rfl⟩

theorem periodic_one (d L : ℕ) [NeZero L] :
    periodic (1 : Glow.Field d L → ℝ≥0∞) := by
  intro f
  rw [Loop.lift_grad]
  exact silent_one ⟨_,fun _ _ => rfl⟩

theorem silent_angle (h : reads x y F) (f : Sites d L → ℝ) (e : f x = f y) :
    grad f ∈ silent (Wave.defect F) := by
  refine ⟨⟨_,fun _ _ => rfl⟩,fun G => ?_⟩
  rw [Wave.defect,Wave.defect,inner_add_right,h f,e,sub_self,add_zero]

theorem periodic_angle (h : reads x y F) : periodic (Wave.defect F) := by
  intro f
  rw [Loop.lift_grad]
  refine ⟨⟨_,fun _ _ => rfl⟩,fun G => ?_⟩
  rw [Wave.defect,Wave.defect,inner_add_right,h]
  simp only [Function.comp_apply,Arc.step,← sub_mul,← Int.cast_sub,Real.cos_add_int_mul_two_pi]

theorem observe_move (e : G ∈ silent O) (k : ℝ) (U : Glow.Field d L → ℝ)
    (H J v : Glow.Field d L) :
    observe (drift k (H+G) J U) O v = observe (drift k H J U) O v := by
  have h : G ∈ space (axes d L) := by rw [axes_space];exact e.1
  unfold observe Wave.test
  refine Eq.trans (over_orbit (y:=v+G) fun z _ => ?_) (across _ h v)
  rw [add_right_comm v G z,e.2,flux,flux,drift,drift,add_right_comm (v+z) G H,← add_assoc (v+z) H G]

end Rail
end HH
