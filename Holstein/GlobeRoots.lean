module

public import Holstein.GlobeBasis
public import Holstein.WaveReplace
public import Holstein.WaveAdd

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

def roots (z : Sites d L) := (univ.erase z).toList

omit [NeZero L] in
@[simp] theorem roots_mem : x ∈ roots z ↔ x≠z := by simp [roots]

theorem roots_proper (z : Sites d L) : basis (poles (roots z)) :=
  proper (nodup_toList _) (z:=z) (by simp)

theorem all_grad (z : Sites d L) (u : Sites d L → ℝ) : Glow.grad u ∈ layer (roots z) := by
  have h : Glow.grad (u - fun _ => u z) = Glow.grad u := by rw [grad_sub,grad_const,sub_zero]
  rw [← h]
  apply layer_in
  intro x e
  simp at e;subst x;simp

theorem entire (z : Sites d L) : layer (roots z) = flat univ := by
  refine le_antisymm (layer_le _ _) fun F ⟨u,e⟩ => ?_
  rw [show F = Glow.grad u from by ext i;exact e i (mem_univ _)]
  exact all_grad _ _

theorem last_sites (t : z ∉ l) (w : l.Nodup) :
    ∃ j, (poles (roots z)).Perm (poles j ++ poles l) := by
  let j := (univ.erase z \ l.toFinset).toList
  have h : j.Disjoint l := by
    rw [List.disjoint_left]
    intro a e
    simp [j] at e
    exact e.2
  refine ⟨j,?_⟩
  unfold poles
  rw [← List.map_append]
  apply List.Perm.map
  refine (List.perm_ext_iff_of_nodup (nodup_toList _) (List.Nodup.append (nodup_toList _) w h)).2 ?_
  intro a
  by_cases e : a=z
  · subst a;simp [t]
  simp [e]
  exact em' _

end Globe
end HH
