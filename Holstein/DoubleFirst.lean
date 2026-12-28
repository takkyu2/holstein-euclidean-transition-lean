module

public import Holstein.DoubleGlued
public import Holstein.BoardPass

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


open Needle

def tuned (x : E → ℂ) :=
  scaled (conj (∏ i ∈ M.Y, tax M.g A S z i)) (M.armed A S z (M.portPhase (onEdge M.g A x)))

variable (x : E → ℂ) (b : ∀ i, ‖x i‖ ≤ 1/2)
include u n a q size t b in
theorem tuned_norm :
    ‖Fold.pairTrace (M.tuned A S z x) (M.tuned A S z x)‖ ≤ background S.D ^ C.card := by
  rw [tuned,pair_scale,armed_self _ _ _ _ _ t (M.pulse_field A x b),twin_many,
    norm_mul,norm_mul,starRingEnd_self_apply,Complex.norm_conj,background,← pow_mul]
  have y := taxes u n a A M.Y
  have a' : ‖∏ i ∈ M.centers, M.twins true {i} A A S z‖ ≤ limit S.D ^ M.centers.card := by
    rw [← prod_const (s:=M.centers)]
    exact (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i _ => M.twin_bound true {i} A A S z (q.small true i) u n a)
  refine (mul_le_mul (mul_self_le_mul_self (norm_nonneg _) y) a' (norm_nonneg _)
    (mul_self_nonneg _)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (ge_one _) (by have := M.center_count;omega)

include q t in
theorem verified (s : M.Outside x) (o : ∀ i, (M.g i).1 ∈ R → x i = 0)
    (a : Disjoint A R) (v : Valid M.g S z) (r : T ⊆ R) :
    Fold.pairTrace (M.tuned A S z x) (Fold.padRight (M.varied A S z R T)) =
      priced M.g (A ∪ T) M.Y S z x := by
  have d : onEdge M.g A x = onEdge M.g (A ∪ T) x := by
    funext i
    by_cases h : (M.g i).1 ∈ T
    · simp [onEdge,o i (r h)]
    simp [onEdge,h]
  change Fold.pairTrace (M.tuned A S z x)
    (scaled (∏ i ∈ R, M.factor S z i (Fold.bit T i))
      (Fold.padRight (M.panel false (A ∪ T) S z))) = _
  rw [tuned,pair_scale,starRingEnd_self_apply,adjust _ _ _ _ (a.mono_right r) v r,
    M.activated _ _ _ _ _ t (M.left A q r) s d,priced,mul_comm]

end Shard.Board
end HH
