module

public import Holstein.GroveSafe

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}

omit [NeZero L] in
theorem box_up (z : Sites d L) (t : r ≤ R) : box z r ⊆ box z R :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans t⟩

omit [NeZero L] in
theorem close_up (S : Finset (Finset (Roads d L))) (t : A ⊆ B) :
    close S A ⊆ close S B := by
  intro e h
  rcases close_mem.mp h with g|⟨D,d,u,v⟩
  · exact within _ _ (t g)
  exact close_mem.mpr (Or.inr ⟨D,d,fun s => u (s.mono_right t),v⟩)

theorem local_layer (h : 3 ≤ L) (u : ∀ x ∈ l, sep x z < r) :
    layer l ≤ spanOn (box z r) := by
  intro F a
  obtain ⟨v,rfl,y⟩ := layer_mem a
  intro ⟨x,i⟩ e
  have p : r < sep x z := lt_of_not_ge fun t => e (mem_filter.mpr ⟨mem_univ _,t⟩)
  have q : sep x z ≤ sep (x+Period.shift i) z +1 := (sep_step h x z i).2
  simp only [grad_eval,y x (fun w => by have := u x w;omega),
    y (x+Period.shift i) (fun w => by have := u _ w;omega),sub_zero]

theorem outside (h : 1 ≤ d) (w : 2*r+1<L) (z : Sites d L) : ∃ x, r < sep x z := by
  by_contra! e
  have a : Loop.cube z r = univ := eq_univ_of_forall fun x => Loop.in_cube.mpr (e x)
  have b := Loop.cube_card z r
  simp only [a,card_univ,Fintype.card_fun,Fintype.card_fin] at b
  exact (Nat.pow_lt_pow_left w (by omega : d≠0)).not_ge b

omit [NeZero L] in
theorem extend (z : Sites d L) (r : ℕ) (n : l.Nodup) (u : ∀ x ∈ l, sep x z < r) :
    ∃ o, (o++l).Nodup ∧ ∀ x, x ∈ o++l ↔ sep x z < r := by
  let o := ((univ.filter fun x => sep x z < r) \ l.toFinset).toList
  have f : o.Disjoint l := by
    rw [List.disjoint_left]
    intro a e
    simp [o] at e
    exact e.2
  refine ⟨o,(nodup_toList _).append n f,fun x => ?_⟩
  by_cases v : x ∈ l
  · simp [v,u _ v]
  simp [o,v]

end Grove
end HH
