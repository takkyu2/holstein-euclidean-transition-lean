module

public import Holstein.GroveRange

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

def siteBox (S : Finset (Finset (Roads d L))) (z : Sites d L) (r n : ℕ) :=
  close S (box z (radius r n))

omit [NeZero L] in
theorem innerBox (S : Finset (Finset (Roads d L))) (z : Sites d L) (r n : ℕ) :
    box z r ⊆ siteBox S z r n :=
  (box_up _ (radius_ge _ _)).trans (within _ _)

theorem climb (v : Nested S) (e : Safe S M) (p : z ∈ M)
    (h : 1 ≤ r) (b : 4*radius r N+1 < L)
    (f : F ∈ spanOn (box z r)) (g : G ∈ spanOn (box z r))
    (s : ∀ n ≤ N, Separates (siteBox S z r n) U) (k : ℝ) :
    ∃ l A, A ⊆ siteBox S z r N ∧ (0 < N → A = siteBox S z r N) ∧
      l.Nodup ∧ (∀ x ∈ l, sep x z < radius r N) ∧
      ∀ i j, Shells (joint S) (offer k F G U i) (offer k F G U j) N A (poles l) := by
  induction N with
  | zero =>
    exact ⟨[],∅,empty_subset _,by omega,List.nodup_nil,by simp,fun _ _ => Shells.start⟩
  | succ n ih =>
    have a := radius_mono (n:=n) (N:=n+1) r (Nat.le_succ n)
    obtain ⟨l,A,q,_,u,y,t⟩ := ih (by omega) (fun i z => s i (by omega))
    obtain ⟨o,d,w⟩ := extend (l:=l) z (radius r (n+1)) u (fun x j => (y x j).trans_le a)
    refine ⟨o++l,_,Subset.refl _,fun _ => rfl,d,fun _ j => (w _).1 j,fun i j => ?_⟩
    have c := innerBox S z r n
    have m := (radius_buffer h n).2
    have w' := wide (S:=S) h n w
    rw [poles,List.map_append] at w' ⊢
    have i₀ := radius_ge r n
    refine Shells.step (t i j) (by omega) (by omega) q (e.bound p _) w'
      (v.clean _).guard ?_
    have t' : layer l ≤ spanOn (siteBox S z r n) :=
      (local_layer (by omega) y).trans (span_in (within _ _))
    exact (s n (by omega)).contained k t' (turn_mem (span_in c f) _) (turn_mem (span_in c g) _)
      (turn_mem (span_in c f) _) (turn_mem (span_in c g) _)

end Grove
end HH
