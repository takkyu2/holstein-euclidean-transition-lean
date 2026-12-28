module

public import Holstein.GlobeRoots

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}

theorem root_free (z x : Sites d L) {B : Glow.Field d L → ℝ≥0∞} (s : Measurable B) :
    over (poles (roots z)) B = over (poles (roots x)) B := by
  by_cases h : z=x
  · rw [h]
  let l := ((univ.erase z).erase x).toList
  have t : l.Nodup := nodup_toList _
  have u : (roots z).Perm (x::l) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_cons.2 ⟨by simp [l],t⟩)).2
    intro a
    by_cases e : a=x
    · subst a;simp [Ne.symm h]
    simp [l,e]
  have v : (roots x).Perm (z::l) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_cons.2 ⟨by simp [l],t⟩)).2
    intro a
    by_cases e : a=z
    · subst a;simp [h]
    simp [l,e]
  have a : pole x + pole z ∈ layer l := by
    have e : Glow.grad (point x + point z - fun _ => 1) = pole x + pole z := by
      rw [grad_sub,grad_const,sub_zero,grad_add];rfl
    rw [← e]
    apply layer_in
    intro y r
    by_cases p : y=x
    · subst y;simp [point,Ne.symm h]
    simp [l,p] at r
    subst y;simp [point,h]
  exact (over_perm (u.map pole) s).trans ((replace_axis B a).trans (over_perm (v.map pole) s).symm)

end Globe
end HH
