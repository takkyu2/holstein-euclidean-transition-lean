module

public import Holstein.Border

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {d L : ℕ} [NeZero L] {S : Type}

variable (M : Model (Z8.Box d L) S) {δ K R η κ w : ℝ} {r : Equiv.Perm S}


def sheet (L : ℕ) [NeZero L] (i : Fin d) :=
  univ.filter fun x : Z8.Box d L => x i = 0

theorem sheet_size (i : Fin d) :
    (sheet L i).card * L ≤ Fintype.card (Z8.Box d L) := by
  let f (z : sheet L i × Fin L) := Function.update z.1.val i z.2
  have p : Function.Injective f := by
    rintro ⟨⟨x,h⟩,t⟩ ⟨⟨y,k⟩,r⟩ a
    change Function.update x i t = Function.update y i r at a
    have g : t = r := by simpa using congrFun a i
    have b : x = y := by
      funext j
      by_cases l : j = i
      · subst j;exact (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
      · simpa [Function.update_of_ne l] using congrFun a j
    simp [b,g]
  simpa using Fintype.card_le_of_injective f p

theorem outside_size : (openBox d L)ᶜ.card * L ≤ d * Fintype.card (Z8.Box d L) := by
  have g : (openBox d L)ᶜ ⊆ univ.biUnion (sheet L (d:=d)) := by
    intro i b
    simpa [openBox,sheet] using b
  refine (Nat.mul_le_mul_right L ((card_le_card g).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  simpa using sum_le_sum (s:=univ) fun i (_ : i ∈ @univ (Fin d) _) => sheet_size (L:=L) i

theorem cube_size (u : M.dirs = axes d L) (n : d ≤ 3) :
    (M.strip (openBox d L)).card * L ≤ 39 * Fintype.card (Z8.Box d L) := by
  refine (Nat.mul_le_mul_right L (M.strip_size _ ((M.axis_count u).trans n))).trans ?_
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (outside_size (d:=d) (L:=L))).trans
    ((Nat.mul_le_mul_left 13 (Nat.mul_le_mul_right _ n)).trans_eq (by ring))

end Model

end Wall
end HH
