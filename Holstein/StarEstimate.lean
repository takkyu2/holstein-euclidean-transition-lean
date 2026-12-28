module

public import Holstein.StarGram
public import Holstein.FiniteField

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas

variable {V P : Type} [DecidableEq V] [Fintype P]
    {C S : Finset V} {r B : ℝ}

theorem estimate (a : Side P) (b : Finset V → Side P) (S : Finset V)
    (k : V → Bool → Bool → ℂ) (z : ℂ)
    (e : ∀ T ⊆ S, ∀ U ⊆ S,
      pairTrace (b T) (b U) = z * ∏ i ∈ S, k i (bit T i) (bit U i))
    (l : 0 ≤ r) (h : 0 ≤ B)
    (u : ‖pairTrace a a‖ ≤ B) (v : ‖z‖ ≤ B)
    (g : ∀ i ∈ S, ‖cross (k i)‖ ≤ r^2) :
    ‖mob (fun T => pairTrace a (b T)) S‖ ≤ B * r^S.card := by
  have x := mob_schwarz a b S
  rw [switch_square _ _ _ _ e,norm_mul,norm_prod] at x
  have c : (∏ i ∈ S, ‖cross (k i)‖) ≤ ∏ _i ∈ S, r^2 := by
    gcongr with i hi
    exact g _ hi
  rw [prod_const,← pow_mul,mul_comm (2:ℕ),pow_mul] at c
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq B,mul_assoc]
  exact x.trans (mul_le_mul u (mul_le_mul v c (by positivity) h) (by positivity) h)

theorem cross_bound {k : Bool → Bool → ℂ} {a : ℂ}
    (p : ∀ i j, ‖k i j - a‖ ≤ r^2/4) : ‖cross k‖ ≤ r^2 := by
  have h (i : Bool) : ‖k i true - k i false‖ ≤ r^2/4 + r^2/4 := by
    rw [← sub_sub_sub_cancel_right (k i true) (k i false) a]
    exact (norm_sub_le ..).trans (add_le_add (p _ _) (p _ _))
  exact (norm_sub_le ..).trans ((add_le_add (h _) (h _)).trans_eq (by ring))

end Fold
end HH
