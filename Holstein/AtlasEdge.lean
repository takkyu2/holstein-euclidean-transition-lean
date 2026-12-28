module

public import Holstein.PhysicalPrecision

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


def area := Set.Icc 0 (Δ-1/32)

theorem room (p : k ∈ area) : |k| < Δ := by
  rw [abs_of_nonneg p.1]
  exact p.2.trans_lt (by linarith)

def Fits (D : Book ρ₀) := wc D.x D.y ≤ 1 ∧ D.s.2 ≤ 1

theorem fits (D : Junction) : Fits D := by
  have p := (D.meet.colors _ _).mpr (Or.inl (show (Cell.pole D.x,Cell.pole D.y) =
    poleP D.x D.y from rfl))
  have q := (D.meet.colors _ _).mpr (Or.inr (Or.inr (show (D.s,D.s) = plane D.s from rfl)))
  have b : D.x^2 + 0^2 ≤ 1 := p.1.2
  have d : D.y^2 + 0^2 ≤ 1 := p.2.1.2
  constructor
  · unfold wc
    nlinarith [sq_nonneg (D.x-1),sq_nonneg (D.y+1)]
  nlinarith [q.1.2,sq_nonneg D.s.1]

theorem poles (w : Solo.Pure c k x y s false) : wc x y ≤ 1 := by
  obtain ⟨A,B,g⟩ := Cell.exists_minimum Δ c k
  have b := g.1.2
  have d := g.2.1.2
  have u : (A,B) = poleP x y ∨ (A,B) = poleM x y := w A B g
  rcases u with u|u <;> simp only [poleP,poleM,Cell.pole,Prod.mk.injEq] at u <;>
    rw [u.1] at b <;> rw [u.2] at d <;> simp only at b d <;> unfold wc <;>
    nlinarith [sq_nonneg (x-1),sq_nonneg (y+1)]

theorem latitude (w : Solo.Pure c k x y s true) : s.2 ≤ 1 := by
  obtain ⟨A,B,g⟩ := Cell.exists_minimum Δ c k
  have f : (A,B) = plane s := w A B g
  have b := g.1.2
  rw [show A = s from congrArg Prod.fst f] at b
  nlinarith [sq_nonneg s.1]

end Atlas
end HH
