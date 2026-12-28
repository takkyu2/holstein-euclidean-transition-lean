module

public import Holstein.OscMode

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

def coordinate (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :=
  mode X false K + mode X true K - (2:ℝ) • diagonal (stagger (X:=X) (K:=K))

theorem same_mode (h : K ≤ L) (b : Bool) (s t : Basis X K) :
    mode X b L (grow h s) (grow h t) = mode X b K s t := by
  have w (x) : Function.update (grow h s) x (grow h t x) = grow h (Function.update s x (t x)) :=
    same_update h x s (t x)
  simp only [mode,Matrix.smul_apply,Matrix.sum_apply,loc,embed,of_apply,w,(grow_inj h).eq_iff]
  cases b <;> rfl

theorem same_coordinate (h : K ≤ L) (s t : Basis X K) :
    coordinate X L (grow h s) (grow h t) = coordinate X K s t := by
  simp only [coordinate,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,same_mode h,
    diagonal_apply,(grow_inj h).eq_iff]
  rfl

theorem unchanged {s t : Basis X K} (e : mode X false K s t ≠ 0) : stagger s = stagger t := by
  simp only [mode,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul] at e
  obtain ⟨x,_,z⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul e)
  have h := right_ne_zero_of_mul z
  simp only [loc,embed,of_apply] at h
  split at h
  · next k =>
      have y := (live (show ladder K (s x) (t x) ≠ 0 from h)).1
      have g (i : Site X) : charge (s i) = charge (t i) := by
        by_cases a : i = x
        · subst i
          unfold charge
          rw [y]
        have b : s i = t i := by simpa [a] using congrFun k i
        rw [b]
      simp only [stagger,sublattice,g]
  · exact (h rfl).elim

theorem commutes (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    diagonal stagger * mode X false K = mode X false K * diagonal stagger := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases h : mode X false K i j = 0
  · simp [h]
  rw [unchanged h,mul_comm]

end Osc
end HH
