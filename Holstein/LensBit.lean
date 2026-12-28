module

public import Holstein.LensExact

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
open Z8
variable {X : Type} [Fintype X] [DecidableEq X] {m K : ℕ}
    {i j : Sites d L} {s t : Basis (Index d m L) K}

theorem bit {x y : Basis X K} {r : Site X} (h : loc r (pairOp K) x y ≠ 0)
    (u : Site X) : (x u).1.2 ≠ (y u).1.2 ↔ u = r := by
  simp only [loc,HH.embed,of_apply] at h
  split at h
  · next a =>
    by_cases e : u = r
    · simp only [pairOp,tensor,of_apply,unitM] at h
      split at h
      · next b => simp [e,b.1,b.2]
      simp at h
    rw [← congrFun a u,Function.update_of_ne e]
    simp [e]
  exact (h rfl).elim

def atomic (K : ℕ) (i j : Sites d L) (x y : Site (Fin m)) :=
  (loc (leg i x) (pairOp K))ᵀ * loc (leg j y) (pairOp K)

omit [NeZero L] in
theorem gate_pair (e : i ≠ j) {x y : Site (Fin m)} (h : atomic K i j x y s t ≠ 0)
    (a b : Site (Fin m)) :
    ((cellAt s i a).1.2 ≠ (cellAt t i a).1.2 ↔ a = x) ∧
    ((cellAt s j b).1.2 ≠ (cellAt t j b).1.2 ↔ b = y) := by
  rw [atomic,Matrix.mul_apply] at h
  obtain ⟨z,_,u⟩ := exists_ne_zero_of_sum_ne_zero h
  have f := bit (x:=z) (y:=s) (r:=leg i x) (left_ne_zero_of_mul u)
  have g := bit (x:=z) (y:=t) (r:=leg j y) (right_ne_zero_of_mul u)
  have p := not_not.mp (mt (g (leg i a)).mp (by simp [leg,e]))
  have q := not_not.mp (mt (f (leg j b)).mp (by simp [leg,e.symm]))
  constructor
  · unfold cellAt
    rw [← p,ne_comm,f]
    simp [leg,Prod.ext_iff]
  unfold cellAt
  rw [← q,g]
  simp [leg,Prod.ext_iff]

def changes (s t : Basis (Index d m L) K) (i : Sites d L) (x : Site (Fin m)) : ℝ :=
  if (cellAt s i x).1.2 = (cellAt t i x).1.2 then 0 else 1

omit [NeZero L] in
theorem isolate (e : i ≠ j) (a b x y : Site (Fin m)) :
    (changes s t i a * changes s t j b) * atomic K i j x y s t =
      if a = x ∧ b = y then atomic K i j x y s t else 0 := by
  by_cases z : atomic K i j x y s t = 0
  · simp [z]
  obtain ⟨f,g⟩ := gate_pair e z a b
  unfold changes
  by_cases h : (cellAt s i a).1.2 = (cellAt t i a).1.2 <;>
    by_cases k : (cellAt s j b).1.2 = (cellAt t j b).1.2 <;>
    simp [← f,← g,h,k]

end Lens
end HH
