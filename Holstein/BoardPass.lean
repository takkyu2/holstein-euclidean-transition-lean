module

public import Holstein.BoardAccuracy

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (A : Finset V) {R T U : Finset V} (S : Trial ρ₀) (z : V → Sew.Tag)
variable {ε : ℝ} (u : Accurate S ε) (n : Neat M.g) (a : Within (radius S.D) z)
    (q : M.Good R) (t : 0 < S.t) {C : Finset V} (size : M.Y.card ≤ 6*C.card)
include u n a


variable [Fintype E] (deg : ∀ D, (touch M.g D).card ≤ 6*D.card)

omit u n a [DecidableEq E] in
include deg in
theorem row_size (i : V) : (M.rowSet i).card ≤ 6 := by
  have h : M.rowSet i ⊆ touch M.g {i} := by
    intro e j
    exact (mem_touch ..).mpr (Or.inl (mem_singleton.mpr (mem_filter.mp j).2))
  exact (card_le_card h).trans ((deg _).trans (by simp))

include q t deg in
theorem passes (y : M.Y = touch M.g C) (s : R ⊆ C) (p : A ⊆ C \ R)
    (e : ε * charge S.D ≤ Fold.accuracy (background S.D) (Fold.margin S.D.c)) :
    ∃ (P : Type) (_ : Fintype P) (l : Fold.Side P) (r : Finset V → Fold.Side P)
      (w : ℂ) (k : V → Bool → Bool → ℂ),
      (∀ T ⊆ R, weight M.g (A ∪ T) S z = Fold.pairTrace l (r T)) ∧
      (∀ T ⊆ R, ∀ U ⊆ R, Fold.pairTrace (r T) (r U) =
        w * ∏ i ∈ R, k i (Fold.bit T i) (Fold.bit U i)) ∧
      ‖Fold.pairTrace l l‖ ≤ background S.D ^ C.card ∧ ‖w‖ ≤ background S.D ^ C.card ∧
      ∀ i ∈ R, ∃ x : ℂ, ∀ j b,
        ‖k i j b - x‖ ≤ Fold.accuracy (background S.D) (Fold.margin S.D.c) := by
  have h : M.Y.card ≤ 6*C.card := y ▸ deg C
  have v := valid u n a
  have d : Disjoint A R := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (p i)).2 j
  refine ⟨_,_,M.fixed A S z,M.varied A S z R,M.backdrop A S z R,M.element A S z,?_,
    fun _ r _ k => M.matrix A S z q t r k,
    M.first_norm A S z u n a q t h,M.last_norm A S z u n a q h,?_⟩
  · intro T j
    have w : A ∪ T ⊆ C := union_subset (p.trans sdiff_subset) (j.trans s)
    rw [M.realize A S z q t d v j,y]
    exact extend _ _ _ _ _ v (touch_sub _ w)
  intro i j
  exact ⟨_,fun b d => (M.switch A S z u n a q j (M.row_size deg i) b d).trans e⟩

end Shard.Board
end HH
