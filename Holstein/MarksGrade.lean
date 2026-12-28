module

public import Holstein.PeriodLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


variable {X : Type} [Fintype X] [DecidableEq X] {i j : Infinity X} {r : ℝ}

def fullQ (s : Infinity X) := ∑ x, zsite (s x).1

omit [DecidableEq X] in
theorem fullQ_number (s : Basis X K) : fullQ (number s) = total s := rfl

theorem down (h : dividePair X r i j ≠ 0) : fullQ i + 2 = fullQ j := by
  obtain ⟨x,p⟩ := witness_pair h
  simp only [pairFull,of_apply,unitM] at p
  split at p
  · next u =>
    have a : (i x).1 = (false,false) ∧ (j x).1 = (false,true) := by
      split at p
      · assumption
      simp at p
    have d : ∑ z ∈ univ.erase x, zsite (i z).1 = ∑ z ∈ univ.erase x, zsite (j z).1 :=
      sum_congr rfl fun z e => by rw [(patch i j x).mp u z (mem_erase.mp e).1]
    rw [fullQ,fullQ,← add_sum_erase _ _ (mem_univ x),← add_sum_erase _
      (fun z => zsite (j z).1) (mem_univ x),d,a.1,a.2]
    norm_num [zsite,sign]
    ring
  exact (p rfl).elim

theorem power_down {n : ℕ} (h : fullPower (dividePair X r) n i j ≠ 0) :
    fullQ i + 2 * n = fullQ j := by
  induction n generalizing j with
  | zero =>
    by_cases e : i=j
    · simp [e]
    simp [fullPower,e] at h
  | succ n ih =>
    rw [fullPower,of_apply] at h
    by_contra z
    apply h
    rw [tsum_eq_sum (s:=∅),sum_empty]
    intro k _
    by_contra e
    have a := ih (left_ne_zero_of_mul e)
    have b := down (right_ne_zero_of_mul e)
    apply z;push_cast;linarith

end Marks
end HH
