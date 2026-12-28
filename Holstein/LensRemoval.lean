module

public import Holstein.LensMixed

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}

/-- Two systems which coincide after deleting B have a volume-independent
ratio even when their individual activities are signed. -/
theorem change_bound {I : Type} [Fintype I] [DecidableEq I] {G : Net I}
    {u w : Finset I → ℝ} (e : G.Light u) (f : G.Light w) (B : Finset I)
    (A : Finset I) (h : ∀ C : Finset I, Disjoint C B → C ⊆ A → u C = w C) :
    Net.partition u A ≤ 3^B.card * Net.partition w A := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    exact le_of_eq (sum_congr rfl (fun C t => h C (by simp) (mem_powerset.mp t)))
  | @insert i B k ih =>
    have h₀ (C : Finset I) (a : Disjoint C B) (b : C ⊆ A.erase i) : u C = w C :=
      h C (by rw [disjoint_insert_right];exact ⟨fun j => (mem_erase.mp (b j)).1 rfl,a⟩) (b.trans (erase_subset _ _))
    have x := (abs_le.mp ((G.healthy e A).2 i)).2
    have y := (abs_le.mp ((G.healthy f A).2 i)).1
    have r : Net.partition u A ≤ (3/2)*Net.partition u (A.erase i) := by
      rw [← div_le_iff₀ (G.healthy e _).1]
      unfold Net.ratio at x;linarith only [x]
    have s : Net.partition w (A.erase i) ≤ 2*Net.partition w A := by
      have j : 1/2 ≤ Net.partition w A / Net.partition w (A.erase i) := by
        unfold Net.ratio at y;linarith only [y]
      rw [le_div_iff₀ (G.healthy f _).1] at j
      linarith only [j]
    have z := ih (A.erase i) (fun C l => h₀ C l)
    rw [card_insert_of_notMem k,pow_succ]
    exact (r.trans (mul_le_mul_of_nonneg_left (z.trans
      (mul_le_mul_of_nonneg_left s (by positivity))) (by norm_num))).trans_eq (by ring)

end Lens
end HH
