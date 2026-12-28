module

public import Holstein.BoughSignal
public import Holstein.PrismAssemble

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard Period
variable {ρ₀ : Option Bool} {d L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (t : 0 < S.t)
    (z : Period.Sites d L → Sew.Tag) {ε : ℝ} (u : Accurate S ε)
    (m : Within (radius S.D) z) (l : ∀ i, (z i).angle = 0)
variable {r : ℝ}

open scoped Classical

def fixBand (σ : Fin 6) (i : Roads d L) := Seam.near σ i.1

def keepReal (σ : Fin 6) (x : Roads d L → ℝ) (q : Roads d L → ℂ) (i : Roads d L) :=
  if fixBand σ i then (x i : ℂ) else q i

theorem real_slice (σ : Fin 6) (x y : Roads d L → ℝ) :
    keepReal σ x (fun i => (y i:ℂ)) = fun i => (Prism.freeze (fixBand σ) x y i:ℂ) := by
  funext i
  by_cases n : fixBand σ i <;> simp [keepReal,Prism.freeze,n]

include v h e a t u m l in
theorem sliced (C : Finset (Sites d L)) (w : C.Nonempty) (σ : Fin 6) (x : Roads d L → ℝ)
    (r₀ : 0 < r) (r₁ : r ≤ 1)
    (j : ε * Board.charge S.D ≤ Fold.accuracy (Shard.background S.D)
      (Prism.cutoff (2*major S.D) r)) :
    Prism.Mild (r^C.card)
      (fun y => note (streets d L) S z (Prism.freeze (fixBand σ) x y) C) := by
  let F := fun q => signal (streets d L) S z C (keepReal σ x q)
  have eq : (fun y => note (streets d L) S z (Prism.freeze (fixBand σ) x y) C) =
      Prism.plug F := by
    funext y
    simp only [F,note,Prism.plug,real_slice]
  rw [eq]
  have b : 1 ≤ 2*major S.D := by linarith only [major_one S.D]
  apply Prism.Patch.raise b r₀ r₁ (card_pos.mpr w)
  constructor
  · intro q d
    refine entire _ C S z (q₀:=fun w => keepReal σ x (q w)) ?_
    intro i
    by_cases n : fixBand σ i
    · simp only [keepReal,ite_eq_left n]
      exact differentiable_const _
    simpa only [keepReal,ite_eq_right n] using d i
  · intro q k
    apply broad v h e S a t z u m l C (keepReal σ x q) _ σ
    · intro i n
      simp [keepReal,fixBand,n]
    intro i
    by_cases n : fixBand σ i
    · simp [keepReal,n]
    simpa only [keepReal,ite_eq_right n] using k i
  intro y
  rw [show F (fun i => (y i:ℂ)) =
      signal (streets d L) S z C (fun i => (Prism.freeze (fixBand σ) x y i:ℂ)) by
        unfold F; rw [real_slice]]
  exact mixed v h e S a t z u m l _ C (Prism.cutoff_pos b r₀).le (Prism.cutoff_le b r₀ r₁) j

end Bough
end HH
