module

public import Holstein.RelayBox
public import Holstein.Crossing

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


def flags (s : State W K) (x : W) := (s x).1.1

omit [Fintype X] [DecidableEq X] in
theorem desc_even {s t : Infinity X} (d : Descend s t) (x : Site X) :
    (s x).1.1 = (t x).1.1 := by
  rcases d x with e|⟨a,b⟩
  · rw [e]
  rw [a,b]

theorem band_even {s t : Infinity X} (w R : ℝ) (a : Color) (n : ℤ)
    (e : axialBare X w R a n s t ≠ 0) (x : Site X) : (s x).1.1 = (t x).1.1 := by
  have h := power_lowers (divide_lower X R) n.natAbs
  unfold axialBare at e
  split at e
  · by_cases f : s=t
    · rw [f]
    simp [axialFull,f] at e
  split at e
  · dsimp only [bareBand] at e
    split at e
    · exact (desc_even (h t s e) x).symm
    exact desc_even (h s t e) x
  exact (e rfl).elim

theorem insertion_even {s t : Infinity X} (o : Option Bool) (w R : ℝ) (a : Color) (n : ℤ)
    (e : Port.uncut o X w R a n s t ≠ 0) (x : Site X) : (s x).1.1 = (t x).1.1 := by
  cases o
  · exact band_even w R a n e x
  have h := power_lowers (divide_lower X R) n.natAbs
  simp only [Port.uncut,singleBare] at e
  split at e
  · by_cases f : s=t
    · rw [f]
    simp [f] at e
  have r : bareBand X R n s t ≠ 0 := fun j => e (by simp only [Matrix.smul_apply,j,smul_zero])
  dsimp only [bareBand] at r
  split at r
  · exact (desc_even (h t s r) x).symm
  exact desc_even (h s t r) x

theorem full_even (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)
    {s t : Basis (Fin m) K} (e : Port.full m K D a u θ s t ≠ 0) : flags s = flags t := by
  simp only [Port.full,filterOp,Matrix.smul_apply,smul_eq_mul,diagonal_mul,Matrix.sum_apply] at e
  obtain ⟨n,_,h⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul e))
  have r := right_ne_zero_of_mul h
  simp only [complexify,Matrix.map_apply,sectionOp,submatrix_apply,ne_eq,
    Complex.ofReal_eq_zero] at r
  exact funext fun x => insertion_even _ _ _ _ _ r x

omit [DecidableEq V] in
theorem insert_even (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ)
    {s t : State (Atom V m) K} (e : insertAll m K D a u θ s t ≠ 0) : flags s = flags t := by
  simp only [insertAll,rel_at,pack_apply] at e
  funext ⟨v,x⟩
  exact congrFun (full_even D (a v) (u v) (θ v)
    (fun h => e (prod_eq_zero (mem_univ v) h))) x

end Sew
end HH
