module

public import Holstein.DrumReach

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
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {δ C J K Z : Glow.Field 2 L} {I : Submodule ℝ (Glow.Field 2 L)} {u m₁ w₁ : ℝ}
variable (a₁ : Patch A l F G U) (i₁ : Clean S A) (m₂ : 3 ≤ L)
    (e₁ : ∀ b, Ready (poles l) (offer k F G U b))
    (q : Localized S x y h) (t₁ : NeutralAt A δ)

include a₁ i₁ m₂ e₁ q t₁

theorem separate_fuse (d : Disjoint A (points x y)) :
    fuse l k F G δ (pitch 0 x y) U h = h := by
  funext X
  let D := pitch 0 x y
  have a : points x y ⊆ Aᶜ := fun _ w => mem_compl.mpr (disjoint_left.mp d.symm w)
  have j (Z : Glow.Field 2 L) (t : Z ∈ spanOn A) : h (X+Z) = h X :=
    q.support _ (clean_other i₁) a _ (fun _ b => t _ (mem_compl.mp b)) X
  have v (b : Bool) : signal D (-Globe.turn δ b) = 1 := by
    have p : signal D δ = 1 := t₁ _ _ d
    cases b
    · change signal D (-δ) = 1
      rw [mirror_signal,p,map_one]
    change signal D (- -δ) = 1
    rw [neg_neg,p]
  have w (b : Bool) : avg (poles l) (offer k F G U b) (signed D 0 F δ h b) X =
      signal D X * h X := by
    refine ((e₁ b).local_eq (q.cap.signed _ _ _ _ b).cont continuous_const
      (i:=fun _ => signal D X * h X) ?_).trans ((e₁ b).const ..)
    intro Z g
    have o : signal D Z = 1 := off_frequency m₂ a₁.sub d Z g
    have u := j _ ((spanOn A).add_mem (a₁.sub g) (turn_mem a₁.f b))
    simp only [signed,phased,zero_add,sub_eq_add_neg,signal_add,v,o,mul_one,add_assoc,u]
  change signal D (-X) * stir (poles l) (offer k F G U) (signed D 0 F δ h) X = h X
  simp only [stir,w,← sum_mul,← Complex.ofReal_sum,shares,Complex.ofReal_one,one_mul,
    ← mul_assoc,← signal_add,neg_add_cancel]
  simp [signal]

theorem preserve_local (t : Twin U U) :
    Localized (insert A S) x y (fuse l k F G δ (pitch 0 x y) U h) := by
  refine ⟨q.cap.fuse e₁ _ _,q.sym.fuse q.cap e₁ t _ _,?_,?_⟩
  · intro B c a C v X
    obtain ⟨g,r⟩ := clean_ins.mp c
    have u := q.support _ r a _ v
    rcases g with b|b
    · exact off_fuse a₁ e₁ q.cap (off_iff.mpr fun i w => v _ (b w)) u _ _ X
    rw [separate_fuse a₁ i₁ m₂ e₁ q t₁ (b.mono_right a)]
    exact u X
  intro d
  rw [separate_fuse a₁ i₁ m₂ e₁ q t₁ (d A (mem_insert_self ..))]
  exact q.free fun B b => d B (mem_insert_of_mem b)

omit q in
theorem Family.update (g : Family S H) (t : Twin U U) :
    Family (insert A S) (fun x y => fuse l k F G δ (pitch 0 x y) U (H x y)) :=
  fun x y => preserve_local a₁ i₁ m₂ e₁ (g x y) t₁ t

end Drum
end HH
