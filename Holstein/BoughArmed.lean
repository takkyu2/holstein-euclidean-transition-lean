module

public import Holstein.BoughRim
public import Holstein.BoughRaw
public import Holstein.DoubleFirst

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


def exposed (x : E → ℂ) (c : ℂ) :=
  scaled (conj c) (M.armed A S z (M.portPhase x))

variable (x : E → ℂ) (b : ∀ i, |(x i).im| ≤ 1/2)
include u n a q size t b in
theorem exposed_norm (c : ℂ) (y : ‖c‖ ≤ (limit S.D)^(2*M.Y.card)) :
    ‖Fold.pairTrace (M.exposed A S z x c) (M.exposed A S z x c)‖ ≤ background S.D ^ C.card := by
  have r (i : ↥M.rim) : |(M.portPhase x i).im| ≤ 1/2 := by
    unfold portPhase;split <;> simpa using b i.1
  rw [exposed,pair_scale,strip_self _ _ _ _ _ t r,twin_many,
    norm_mul,norm_mul,starRingEnd_self_apply,Complex.norm_conj,background,← pow_mul]
  have a' : ‖∏ i ∈ M.centers, M.twins true {i} A A S z‖ ≤ limit S.D ^ M.centers.card := by
    rw [← prod_const (s:=M.centers)]
    exact (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i _ => M.twin_bound true {i} A A S z (q.small true i) u n a)
  refine (mul_le_mul (mul_self_le_mul_self (norm_nonneg _) y) a' (norm_nonneg _)
    (mul_self_nonneg _)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (ge_one _) (by have := M.center_count;omega)


include t in
theorem bough_pair (B : Finset V) (h : M.Agree true M.centers A B)
    (p : M.Outside x) :
    Fold.pairTrace (M.armed A S z (M.portPhase x))
      (Fold.padRight (M.panel false B S z)) = Bough.draw M.g B M.Y S z x := by
  rw [M.paired _ _ _ _ _ t h,Bough.draw,
    Bend.rename S (M.fullVertices B) M.fullEdges (r:=fun i => x i.1) (M.full_fit B _ p)]
  refine congrArg (Bend.entry S _ _) ?_
  funext i;cases i <;> rfl

end Shard.Board
end HH
