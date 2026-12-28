module

public import Holstein.SpreadMove

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

def Window (z : Sites d L) (m : ℕ) (x : Sites d L) := ∀ i, Loop.pos z i x < m
open scoped Classical
def block (m : ℕ) (z : Sites d L) := univ.filter (Window z m)
def pool (m : ℕ) (z : Sites d L) (x : Sites d L) := if x ∈ block m z then ((m:ℝ)^d)⁻¹ else 0

omit [NeZero L] in
theorem on_block : x ∈ block m z ↔ Window z m x := by simp [block]

theorem block_size (m : ℕ) (z : Sites d L) : (block m z).card ≤ m^d := by
  let t (x : ↥(block m z)) (i : Fin d) : Fin m :=
    ⟨Loop.pos z i x, on_block.mp x.property i⟩
  have h : Function.Injective t := by
    intro u v e
    apply Subtype.ext
    funext i
    have w := congrArg Fin.val (congrFun e i)
    exact sub_left_inj.mp (Fin.ext w : u.val i - z i = v.val i - z i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective t h

theorem pool_sq (h : 0 < m) (z : Sites d L) :
    ∑ x, pool m z x ^ 2 ≤ ((m:ℝ)^d)⁻¹ := by
  have g : ∑ x, pool m z x ^ 2 = (block m z).card * (((m:ℝ)^d)⁻¹)^2 := by
    unfold pool
    simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_const,nsmul_eq_mul]
  rw [g]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast block_size m z :
    ((block m z).card:ℝ) ≤ (m:ℝ)^d) (by positivity)).trans (by field_simp;exact le_rfl)

omit [NeZero L] in
theorem block_near (h : x ∈ block m z) : sep x z ≤ m :=
  Finset.sup_le fun i _ => (min_le_left ..).trans ((on_block.mp h i).le)

end Spread
end HH
