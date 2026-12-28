module

public import Holstein.PinPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {d L : ℕ} [NeZero L] {S : Type}

variable (M : Model (Z8.Box d L) S) {δ K R η κ w : ℝ} {r : Equiv.Perm S}


def allowance (S : Type) [Fintype S] (B : ℝ) := (17*B + log (size S))*39

theorem cube_bound [Fintype S] (u : M.dirs = axes d L) (m : 2 ≤ d) (v : d ≤ 3)
    (h : M.Control K R η r) (w' : M.Balanced δ w) (s : M.Strong K R δ η κ)
    (g : 12000 ≤ κ) (l : exp (-(κ/2)) ≤ δ) {B : ℝ} (e : M.LocalBound B)
    (a : S) : w ≤ M.pressure ∧ M.pressure ≤ w + allowance S B / L := by
  obtain ⟨⟨p,f⟩,z⟩ := w' (M.col a)
  refine ⟨z ▸ M.true_price f,?_⟩
  have t := M.pinned_price e ((M.axis_count u).trans v)
    (M.cube_peierls u m v h w' s g l) (u:=a) rfl ((exp_pos _).le.trans l) f
  rw [z] at t
  have b : 0 ≤ 17*B + log (size S) := add_nonneg (mul_nonneg (by norm_num) e.nn)
    (log_natCast_nonneg _)
  have q : ((M.strip (openBox d L)).card:ℝ)*L ≤ 39*size (Z8.Box d L) := by
    unfold size; exact_mod_cast M.cube_size u v
  have i : (0:ℝ) < L := by exact_mod_cast (NeZero.pos L)
  rw [← sub_le_iff_le_add',le_div_iff₀ i]
  apply le_of_mul_le_mul_right _ (size_pos (Z8.Box d L))
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left q b,mul_le_mul_of_nonneg_right t i.le]

end Model

end Wall
end HH
