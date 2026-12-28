module

public import Holstein.ClearFaces

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}

theorem edge_off {f : Z8.Box d L → Z8.Box d L} {a x t : Z8.Box d L}
    (h : ∀ e ∈ M.seam f, e.1 ∈ shiftedBox a ∧ dst e ∈ shiftedBox a)
    (g : t ∈ M.dirs) (p : x ∉ shiftedBox a ∨ x+t ∉ shiftedBox a) :
    f x = f (x+t) := by
  by_contra b
  obtain ⟨c,v⟩ := h (x,t) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,g⟩,b⟩)
  exact p.elim (fun l => l c) (fun l => l v)

theorem same_off {f : Z8.Box d L → Z8.Box d L} {a x : Z8.Box d L}
    (u : M.dirs = axes d L)
    (h : ∀ e ∈ M.seam f, e.1 ∈ shiftedBox a ∧ dst e ∈ shiftedBox a)
    (p : x ∉ shiftedBox a) : f x = f a := by
  simp only [in_shifted,openBox,mem_filter,mem_univ,true_and,not_forall,
    Pi.sub_apply,ne_eq,not_not,sub_eq_zero] at p
  obtain ⟨i,w⟩ := p
  let g := fun v : Z8.Box d L => Function.update (a+v) i (a i)
  suffices r : ∀ v, f (g v) = f a by simpa [g,← w] using r (x-a)
  apply M.axis_span u
  · simp [g]
  intro v t ht b
  have q := ht
  rw [u,axes] at q
  obtain ⟨j,_,rfl⟩ := mem_image.mp q
  by_cases e : i = j
  · subst j
    refine (congrArg f ?_).trans b
    funext l
    by_cases z : l = i
    · subst l; simp [g]
    · simp [g,Function.update_of_ne z,Z8.delta,Pi.single_eq_of_ne z]
  have k : g (v+Z8.delta j true) = g v + Z8.delta j true := by
    funext l
    by_cases z : l = i
    · subst l; simp [g,Z8.delta,Pi.single_eq_of_ne e]
    · simp [g,Function.update_of_ne z,add_assoc]
  rw [k]
  refine (M.edge_off h ht (.inl ?_)).symm.trans b
  exact fun l => (mem_filter.mp ((in_shifted ..).mp l)).2 i (by simp [g])

end Wall.Model
end HH
