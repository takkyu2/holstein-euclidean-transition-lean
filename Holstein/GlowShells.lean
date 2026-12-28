module

public import Holstein.GlowCover

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8 Wave
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}
variable {F : Field d L}
variable {I J : Submodule ℝ (Field d L)} {l m : List (Field d L)}
    {U V : Field d L → ℝ} {A : Finset (Roads d L)}
variable {B C : Finset (Roads d L)} {p : ℝ}
variable {Γ : Submodule ℝ (Field d L)} {N : ℕ}

def preserves (Γ : Submodule ℝ (Field d L)) (A : Finset (Roads d L)) :=
  ∀ v ∈ Γ, limitTo A v ∈ Γ

omit [NeZero L] in
theorem preserves_top (A : Finset (Roads d L)) : preserves ⊤ A :=
  fun _ _ => Submodule.mem_top

omit [NeZero L] in
theorem preserves_inf (g : preserves I A) (h : preserves J A) : preserves (I ⊓ J) A :=
  fun _ p => ⟨g _ p.1,h _ p.2⟩

theorem preserves_inside (h : B ⊆ A) : preserves (flat B) A :=
  fun _ p => crop (Subset.refl _) h p

theorem preserves_outside (h : Disjoint B A) : preserves (flat B) A := by
  intro v _
  refine ⟨fun _ => 0,fun e a => ?_⟩
  rw [val_off (disjoint_left.mp h a),grad_eval,sub_zero]

theorem cover_inside (u : A ⊆ box z r) (f : Buffer z r l B) : A ⊆ B := by
  intro e y
  exact f.1 (mem_filter.mpr ⟨mem_univ _,
    ((mem_filter.mp (u y)).2).trans ((Nat.le_mul_of_pos_left r
      (by norm_num [zoom] : 0 < zoom)).trans (by omega))⟩)

theorem guard (a : 1 ≤ d) (b : d ≤ 3) (h : 4*(zoom*r+1)<L) (j : 1 ≤ r)
    (u : A ⊆ box z r) (f : Buffer z r (l++m) B) (g : C ⊆ A)
    (w : preserves Γ A) (p : contained U V m A) :
    Screen (Γ ⊓ flat C) (Γ ⊓ flat B) l m U V :=
  barrier a b h j u f.2 (fun _ q => f.no_curl (by omega) q.2)
    (fun _ e => ⟨w _ e.1,crop (g.trans (cover_inside u f)) g e.2⟩) p

end Glow
end HH
