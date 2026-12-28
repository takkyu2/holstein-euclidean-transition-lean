module

public import Holstein.WallPrior

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}
variable [Fintype S] {δ K R η κ : ℝ} {r : Equiv.Perm S} {p : Dist (V → S)} {P : (V → S) → Prop}

omit [AddCommGroup V] in
theorem fixed_label (i : V) (a : Color) (c : p.prob (fun x => M.col (x i) ≠ a) ≤ δ)
    (h : δ ≤ 1/4) {x : V → S} (v : ∀ y, 0 < p.w y → M.col (x i) = M.col (y i)) :
    M.col (x i) = a := by
  by_contra g
  have b : 1 ≤ p.prob (fun y => M.col (y i) ≠ a) :=
    p.below fun y l => by rw [ite_eq_left (show M.col (y i) ≠ a from fun q => g ((v y l).trans q))]
  linarith

omit [AddCommGroup V] in
theorem agree_label {a b : Color}
    (c : p.prob (fun x => M.col (x i) ≠ a) ≤ δ)
    (d : p.prob (fun x => M.col (x j) ≠ b) ≤ δ) (h : δ ≤ 1/4)
    (e : p.prob (fun x => M.col (x i) ≠ M.col (x j)) ≤ 1/4) : a = b := by
  by_contra z
  have g : 1 ≤ p.prob (fun x => M.col (x i) ≠ a) +
      p.prob (fun x => M.col (x j) ≠ b) + p.prob (fun x => M.col (x i) ≠ M.col (x j)) := by
    unfold Dist.prob
    rw [← p.add,← p.add]
    refine p.below fun x _ => ?_
    split_ifs <;> grind
  linarith

theorem patch_colors (s : M.Sparse B κ p) (w : M.FixedEnds B P)
    (r : ∀ x, 0 < p.w x → P x) (t : ∃ x, P x) (h : 12000 ≤ κ)
    (l : δ ≤ 1/4) (a : V → Color) (q : ∀ i, p.prob (fun x => M.col (x i) ≠ a i) ≤ δ) :
    ∃ f labels, M.seam f = B ∧ (∀ x, P x → M.Painted f labels x) ∧
      ∀ i, M.Concentrated (patch f i) (labels i) δ p := by
  let f := M.regions B
  have b (i j : V) (v : f i = f j) : a i = a j :=
    M.keep_value a (fun _ z d => M.agree_label (q _) (q _) l (M.one_more s h z d)) v
  have fixed (x) (g : P x) (e) (v : e ∈ B) :
      M.col (x e.1) = a e.1 ∧ M.col (x (dst e)) = a (dst e) :=
    ⟨M.fixed_label _ _ (q _) l fun y k => (w.2 _ _ g (r _ k) e v).1,
     M.fixed_label _ _ (q _) l fun y k => (w.2 _ _ g (r _ k) e v).2⟩
  obtain ⟨x,g⟩ := t
  have d : M.seam f = B := by
    refine Subset.antisymm (M.subset_seam _) ?_
    intro e v
    obtain ⟨j,y⟩ := M.in_flaws.mp (w.1 x g v)
    obtain ⟨o,k⟩ := fixed x g e v
    exact mem_filter.mpr ⟨j,fun l => y (o.trans ((b _ _ l).trans k.symm))⟩
  let labels (u : V) := if v : ∃ i, f i = u then a v.choose else a u
  have lab (i : V) : a i = labels (f i) := by
    have z : ∃ j, f j = f i := ⟨i,rfl⟩
    rw [show labels (f i) = _ from dite_eq_left z]
    exact b _ _ z.choose_spec.symm
  refine ⟨f,labels,d,?_,?_⟩
  · intro y p e v
    rw [d] at v
    obtain ⟨l,v'⟩ := fixed y p e v
    exact ⟨l.trans (lab _),v'.trans (lab _),(M.in_flaws.mp (w.1 y p v)).2⟩
  intro i j z
  rw [← (mem_patch ..).mp z,← lab]
  exact q _

end Wall.Model
end HH
