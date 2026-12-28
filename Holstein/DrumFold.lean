module

public import Holstein.DrumFan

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
variable {Φ : Token 2 L → Glow.Field 2 L} {p₀ : List (Token 2 L)}
    {T : Finset (Finset (Roads 2 L))} {W : Glow.Field 2 L → ℝ}
    {q : Loop.Tile 2 L ℤ} {s₀ : Flip.Sample 2 L}
    {V₀ : Finset (Sites 2 L) → Glow.Field 2 L → ℝ}
theorem fold_signs (g : Stack ∅ p S B u k n Q U) (r : Plan k ∅ p)
    (e : 3 ≤ L) (h : cold k) (t : 0 ≤ u) (d : Layout p₀)
    (m : ∀ a ∈ p, a ∈ p₀) (l₀ : Pure Φ p₀) (w : Packed p₀ S) (q₀ : Family S H) :
    ∃ T W V H', Scene p₀ T k W V ∧ Family T H' ∧
      (∀ C, observe V 1 C = stream k U 1 0 p C 0) ∧
      ∀ x y C, port k V (pitch 0 x y) (H' x y) C 0 =
        fan Φ k U (pitch 0 x y) (H x y) p C 0 := by
  induction p generalizing S B n Q U H with
  | nil => exact ⟨_,_,_,_,final_scene g e h d w,q₀,unchanged k U,fun _ _ _ => rfl⟩
  | cons a p ih =>
    obtain ⟨B,j⟩ := g.align h.min r
    obtain ⟨A,l,c,f,y,z⟩ := local_choice j r
    have v := m a List.mem_cons_self
    have o := l₀ a v
    have s : Packed p₀ (insert A S) := by
      intro X b
      rcases mem_insert.mp b with rfl|b
      · exact ⟨a,v,y⟩
      exact w _ b
    have ready₀ := local_ready c.patch j.law.stable (joint_le _) j.law.elastic j.law.nn
    have i : NeutralAt A (Φ a) := fun x y d => o.2 _ _ (d.mono_left z)
    have u₀ := Family.update c.patch c.clean e ready₀ i q₀ j.law.even
    obtain ⟨T,W,V,H',p₁,q₁,x₁,b₁⟩ :=
      ih (j.pop r (by decide) (by decide) h.min t c f) r.tail
        (fun a g => m a (List.mem_cons_of_mem _ g)) s u₀
    refine ⟨T,W,V,H',p₁,q₁,fun C => (x₁ C).trans (consume j r c C),fun x y C => ?_⟩
    rw [b₁]
    conv_rhs => rw [fan]
    exact fan_step c.patch j.law.stable (joint_le _) j.law.elastic j.law.nn o.1
      (q₀ x y).cap (remaining_off r c) Φ C (pitch 0 x y) (Submodule.zero_mem _)

theorem family_one (L : ℕ) [NeZero L] : Family (L:=L) ∅ (fun _ _ _ => 1) :=
  fun x y => ⟨(Insertion.one x y).cap,(Insertion.one x y).sym,fun _ _ _ _ _ _ => rfl,fun _ => rfl⟩

theorem from_seed (g : Seed (regions ∅ p) u k U) (r : Plan k ∅ p) (e : 3 ≤ L)
    (h : cold k) (d : Layout p) (l₀ : Pure Φ p) :
    ∃ T W V H, Scene p T k W V ∧ Family T H ∧
      (∀ C, observe V 1 C = stream k U 1 0 p C 0) ∧
      ∀ x y C, port k V (pitch 0 x y) (H x y) C 0 =
        fan Φ k U (pitch 0 x y) (fun _ => 1) p C 0 :=
  fold_signs (g.start r h.min) r e h g.pos d (fun _ z => z) l₀
    (fun _ t => (notMem_empty _ t).elim) (family_one _)

end Drum
end HH
