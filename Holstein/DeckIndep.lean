module

public import Holstein.DeckPanel

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {R : Glow.Field d L → ℝ} {r w : Sites d L → ℝ≥0∞} {c t₀ j₀ : ℝ≥0∞}
variable (f : Panel b τ R M C A B)
include f

omit f in
theorem total_eq (τ : ℝ) (R : Glow.Field d L → ℝ) (A : Finset (Roads d L))
    (O : Glow.Field d L → ℝ≥0∞) :
    total τ R A O = fun D => Cove.scale (axes d L)*Melt.thermal τ R Aᶜ O D := by
  funext D
  unfold total integrand Cove.mean Melt.thermal
  rw [bond_eq]

theorem Panel.law :
    Crest.Law b (Arc.strength τ) (fun F => total τ R (A ∪ B) (Wave.defect F) 0)
      (total τ R (A ∪ B) 1) (fun x => Crest.bill b M x * total τ R (A ∪ B) 1 0) := by
  have w := f.frame.law.scale (Cove.scale (axes d L))
  simpa only [total_eq,mul_left_comm (Cove.scale (axes d L))
    (Crest.bill b M _)] using w

theorem Panel.split (e : Continuous O) (t : ∀ x ∈ C, idle O (pole x)) (D : Glow.Field d L) :
    total τ R (A ∪ B) O D = total τ R A O D * mass τ B D := by
  have y : integrand τ R (A ∪ B) O = fun z => integrand τ R A O z * bond τ B z := by
    funext z;rw [integrand,bond_union f.apart,integrand,mul_assoc]
  rw [total,y]
  refine Cove.multiply (measurable f.frame.smooth.cont e τ A) (bond_meas τ B) ?_ D
  intro u g
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp g
  by_cases s : x ∈ C
  · left
    have p (F : Glow.Field d L) : integrand τ R A O F = O F * integrand τ R A 1 F := by
      simp only [integrand,Melt.readings,Pi.one_apply,one_mul,mul_assoc]
    intro F r
    rw [p,p,t _ s _ _,f.plain _ s _ _]
  exact .inr (f.rest _ s)

theorem Panel.full (D : Glow.Field d L) :
    total τ R (A ∪ B) 1 D = total τ R A 1 D * mass τ B D :=
  f.split continuous_const (fun _ _ _ _ => rfl) D

end Deck
end HH
