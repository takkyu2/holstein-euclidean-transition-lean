module

public import Holstein.PortTilt

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Solo

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase

variable {c H x y r U k : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}
    {g : Cell.Spin → ℝ} {w : Text} {a : Bool}


def Pure (c k x y : ℝ) (s : Cell.Spin) (a : Bool) :=
  ∀ A B, Cell.Minimizes Δ c k A B →
    if a then (A,B) = plane s else (A,B) = poleP x y ∨ (A,B) = poleM x y

theorem pure_strict (e : Meeting c H x y s) (b : 1000000 ≤ c)
    (p : k ∈ Set.Icc 0 (Δ-1/32)) (l : if a then H < k else k < H) :
    ∃ X Y : ℝ, ∃ t : Cell.Spin, 3/4 ≤ wc X Y ∧ 1/3 < t.2 ∧ Pure c k X Y t a := by
  obtain ⟨R,K,f,_,_,_,_,z,_⟩ := Cell.unit_cell c b
  obtain ⟨v,j,_,_,g,m⟩ := z k p
  have d : 3/4 ≤ wc (f k).1 (f k).2 := by unfold wc;linarith [v.1,j.2]
  obtain ⟨_,_,i,_,_,n⟩ := endpoints d
  refine ⟨_,_,_,d,g,?_⟩
  intro A B h
  rcases (m A B).mp h with h'|⟨_,rfl,rfl⟩
  · have u : (A,B) = poleP (f k).1 (f k).2 ∨ (A,B) = poleM (f k).1 (f k).2 := by
      rcases h'.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl rfl
      exact .inr rfl
    cases a
    · exact u
    have q : super (A,B) = 1 := e.above k ⟨l,p.2⟩ A B h
    rcases u with u|u
    · rw [u,i] at q;exact (zero_ne_one q).elim
    rw [u,n] at q;exact (zero_ne_one q).elim
  cases a
  · have q := e.below k ⟨p.1,l⟩ _ _ h
    exact (one_ne_zero ((plane_color _).2.2.symm.trans q)).elim
  exact rfl

end Solo
end HH
