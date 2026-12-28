module

public import Holstein.GroveLaw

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
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}

theorem Law.update (p : Law S (insert D T) B u v k m δ P U)
    (d₀ : 1 ≤ d) (d₁ : d ≤ 3) (a : Stage S z R N k U F G A l)
    (b : Disjoint B A) (h : D ⊆ A) (n : A.Nonempty) (c : Clean T A)
    (y : 0 < m+δ) (w : 16*(m+δ) ≤ k)
    (f : F ∈ joint S) (e : k*(‖F‖+‖G‖) ≤ v) (q : u*(A.card:ℝ)+v ≤ s)
    (t : 2*(12*k*(‖F‖+‖G‖)/2^N)^2 ≤ δ) :
    Law (insert A S) T (B ∪ A) u v k m δ (fun x => P x + Globe.charge A s x)
      (settle l k F G U) := by
  have j := a.patch.locality p.stable (joint_le _)
  have r (C : Finset (Roads d L)) (i : Clean (insert A S) C) (g : Clean T C) :
      Clean (insert D T) C :=
    clean_ins.mpr ⟨(clean_ins.mp i).1.of_sub h,g⟩
  refine ⟨p.tree.insert a.clean,p.pos,p.budget,?_,settle_even p.even _ _ _ _,
    fun C i g => j.clean (p.sep C (clean_ins.mp i).2 (r C i g)) (clean_ins.mp i).1,?_⟩
  · rw [joint_insert]
    have u' := p.lip A a.clean (clean_ins.mpr ⟨Or.inl h,c⟩)
    refine a.patch.gather p.stable (joint_le _) d₀ d₁ b a.clean.permits f a.shield y w t
      u' (rate_nn p.pos p.budget B A) ?_
    simp only [rate,disjoint_iff_inter_eq_empty.mp b,card_empty,Nat.cast_zero,mul_zero,add_zero]
    linarith only [q,e]
  intro C i g
  have u' := p.lip C (clean_ins.mp i).2 (r C i g)
  rcases (clean_ins.mp i).1 with i'|i'
  · exact (a.patch.cost_settle p.stable (joint_le _) i' (rate_nn p.pos p.budget B C) u').grow
      ((add_le_add_right e _).trans (rate_pay p.budget b n i'))
  refine (j.off u' i').grow ?_
  simp only [rate_next b,disjoint_iff_inter_eq_empty.mp i',card_empty,Nat.cast_zero,mul_zero,add_zero]
  exact le_rfl

end Grove
end HH
