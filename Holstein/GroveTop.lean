module

public import Holstein.GroveClimb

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

structure Stage (S : Finset (Finset (Roads d L))) (z : Sites d L) (R N : ℕ) (k : ℝ)
    (U : Glow.Field d L → ℝ) (F G : Glow.Field d L)
    (A : Finset (Roads d L)) (l : List (Sites d L)) : Prop where
  inside : A ⊆ box z R
  poles_in : ∀ x ∈ l, sep x z < R
  clean : Clean S A
  patch : Patch A l F G U
  shield : ∀ i j, Shells (joint S) (offer k F G U i) (offer k F G U j) N A (poles l)

theorem make_stage (d₀ : 1 ≤ d) (v : Nested S) (e : Safe S M) (p : z ∈ M)
    (h : 1 ≤ r) (n : 0 < N) (u : 2*radius r N ≤ R) (b : 2*R+1 < L)
    (f : F ∈ spanOn (box z r)) (g : G ∈ spanOn (box z r))
    (s : ∀ A, Clean S A → box z r ⊆ A → A ⊆ box z R → Separates A U) (k : ℝ) :
    ∃ A l, Stage S z R N k U F G A l ∧ box z r ⊆ A := by
  have a (i : ℕ) (t : i ≤ N) : siteBox S z r i ⊆ box z R :=
    (e.bound p _).trans (box_up _ ((Nat.mul_le_mul_left 2 (radius_mono _ t)).trans u))
  have q (i : ℕ) (t : i ≤ N) := s _ (v.clean _) (innerBox S z r i) (a i t)
  obtain ⟨l,A,_,w,j,y,t⟩ := climb v e p h (N:=N) (by omega) f g q k
  have m := w n
  subst A
  obtain ⟨x,g₀⟩ := outside d₀ b z
  have c := innerBox S z r N
  refine ⟨_,l,⟨a N le_rfl,fun x h => ?_,v.clean _,⟨q N le_rfl,?_,span_in c f,
    span_in c g,j,⟨x,fun h => ?_⟩⟩,t⟩,c⟩
  · have := y x h;omega
  · exact (local_layer (by have := radius_ge r N;omega) y).trans (span_in (within _ _))
  have := y x h;omega

end Grove
end HH
