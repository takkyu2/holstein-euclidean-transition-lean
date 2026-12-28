module

public import Holstein.DrumCompact
public import Holstein.DeckPart
public import Holstein.ColorNet

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Sea Melt
variable {L b : ℕ} [NeZero L] {x y z : Sites 2 L} {G F : Glow.Field 2 L}
    {R : Glow.Field 2 L → ℝ} {k τ : ℝ} {A B I T : Finset (Roads 2 L)}
    {C M X Y : Finset (Sites 2 L)}

open Deck Gas
open scoped Classical
variable {j₃ : 2 ≤ 3} {f : Sites 2 L → ℝ} {Q : Finset (Sites 2 L)} {p : ℝ}
    {w₀ : (Roads 2 L → ℝ) → Finset (Sites 2 L) → ℝ}

theorem idle_layer {O : Glow.Field 2 L → ℝ≥0∞} {l : List (Sites 2 L)}
    (a : ∀ x ∈ l, Cove.idle O (pole x)) (t : F ∈ layer l) (G) : O (G+F) = O G := by
  induction l generalizing F G with
  | nil =>
    have h : F ∈ space [] := t
    rw [space,Submodule.mem_bot] at h
    rw [h,add_zero]
  | cons x l ih =>
    obtain ⟨s,v,h,rfl⟩ := space_iff.mp (show F ∈ space (pole x :: poles l) from t)
    rw [← add_assoc,ih (fun z b => a _ (List.mem_cons_of_mem _ b)) h,a _ List.mem_cons_self]

theorem idle_grad {O : Glow.Field 2 L → ℝ≥0∞} (a : ∀ x ∈ C, Cove.idle O (pole x))
    (t : ∀ x ∉ C, f x = 0) (G) : O (G+grad f) = O G :=
  idle_layer (l:=C.toList) (fun x w => a _ (mem_toList.mp w)) (layer_in (by simpa using t)) G

theorem idle_defect (x y : Sites 2 L) (F : Glow.Field 2 L)
    (t : f x-f y=π ∨ f x-f y= -π) :
    Wave.defect (pitch 0 x y) F + Wave.defect (pitch 0 x y) (F+grad f) = 2 := by
  unfold Wave.defect
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (cos_le_one _)),
    inner_add_right,pitch_zero]
  conv_rhs => rw [← ENNReal.ofReal_ofNat (n:=2)]
  congr 1
  rcases t with a|a
  · rw [a,cos_add_pi];ring
  rw [a,← sub_eq_add_neg,cos_sub_pi];ring

theorem idle_total (c : Continuous R) (q : Melt.cyclic R) (τ : ℝ)
    (d : f x-f y=π ∨ f x-f y= -π)
    (t : ∀ F, integrand τ R A 1 (F+grad f) = integrand τ R A 1 F) :
    Deck.total τ R A (Wave.defect (pitch 0 x y)) 0 = Deck.total τ R A 1 0 := by
  let D := pitch 0 x y
  let P := integrand τ R A (Wave.defect D)
  let W := integrand τ R A 1
  have m := Deck.measurable c (Wave.defect_cont D) τ A
  have v := Cove.slide_grad m (Deck.periodic q (Rail.periodic_angle (pitch_zero x y)) _ _) 0 f
  rw [Cove.shift] at v
  have e (F) : P F + P (F+grad f) = 2*W F := by
    have i (F) : P F = Wave.defect D F * W F := by simp [P,W,integrand,readings,mul_assoc]
    rw [i,i,show W (F+grad f) = W F from t F,← add_mul,idle_defect _ _ _ d]
  have j := Cove.mean_add (axes 2 L) (A:=P) (B:=fun F => P (F+grad f))
    m (m.comp (by fun_prop : Measurable fun F => F+grad f)) 0
  change Cove.mean (axes 2 L) (fun F => P (F+grad f)) 0 = Cove.mean (axes 2 L) P 0 at v
  simp only [e,v,← two_mul] at j
  have y₀ : Measurable W := Deck.measurable c continuous_const τ A
  rw [Cove.mean_mul _ y₀] at j
  exact (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp j.symm

end Drum
end HH
