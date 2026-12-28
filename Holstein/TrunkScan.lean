module

public import Holstein.TrunkFirst

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable {N N' : Finset (Sites d L) → Prop} {p q : List (Finset (Sites d L))}

inductive Scan (b : ℕ) (μ : Sites d L → ℕ) (N : Finset (Sites d L) → Prop) :
    Finset (Sites d L) → List (Finset (Sites d L)) → Finset (Sites d L) → Prop
  | done {X : Finset (Sites d L)} (e : ∀ A, ¬Ready b μ N X A) : Scan b μ N X [] X
  | next {X A Y : Finset (Sites d L)} {p : List (Finset (Sites d L))}
      (pick : winner (First b μ N X) A) (rest : Scan b μ N (X \ A) p Y) :
      Scan b μ N X (A::p) Y

theorem scan (b : ℕ) (μ : Sites d L → ℕ) (N : Finset (Sites d L) → Prop)
    (X : Finset (Sites d L)) : ∃ p Y, Scan b μ N X p Y := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : ∃ A, Ready b μ N X A
    · have p := first_exists h
      have t := Classical.choose_spec p
      obtain ⟨x,i⟩ := t.live
      have e : X \ Classical.choose p ⊂ X :=
        ⟨sdiff_subset,fun j => (mem_sdiff.mp (j (t.sub i))).2 i⟩
      obtain ⟨q,Y,r⟩ := ih _ e
      exact ⟨_,Y,Scan.next ⟨p,rfl⟩ r⟩
    exact ⟨[],X,Scan.done (not_exists.mp h)⟩

theorem Scan.unique (h : Scan b μ N X p Y) (g : Scan b μ N X q Z) : p=q ∧ Y=Z := by
  induction h generalizing q Z with
  | done e =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | next u => exact (e _ u.is.toReady).elim
  | next u _ ih =>
    cases g with
    | done e => exact (e _ u.is.toReady).elim
    | next v t =>
      obtain rfl := u.unique v
      obtain ⟨rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl⟩

end Trunk
end HH
