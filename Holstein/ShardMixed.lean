module

public import Holstein.BoardPass
public import Holstein.ShardCut

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {d L N : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t)
open Period


structure Precise (S : Trial ρ₀) (ε : ℝ) : Prop extends Accurate S ε where
  error : ε * Board.charge S.D ≤ Fold.accuracy (background S.D) (Fold.margin S.D.c)

variable {ε : ℝ} (u : Precise S ε)

include v h e

include a c t u in

theorem mixed (x : Tri.Config d N L) (i : ℂ) (k : i ∈ Fold.tube S.D.c)
    (C : Finset (Sites d L)) :
    ‖mob (mark (streets d L) S x i) C‖ ≤ Fold.margin S.D.c ^ C.card := by
  have y := in_radius S x k
  obtain ⟨s,b,R,l,p,g⟩ := Seam.centers v e C
  apply Fold.local_test _ (bg_ge S.D)
    (Fold.margin_pos c).le ((Fold.margin_le c).trans (by norm_num [Net.dilute])) l g
  intro A j
  let M := cut v e p C
  exact M.passes A S _ u.toAccurate (street_neat d h) y (good v e p a l)
    t (touch_size v) rfl l j u.error

theorem periodic (S : Run) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t)
    {ε : ℝ} (u : Precise S ε) :
    Gas.Diagram S.D.c v (activities (formula (d:=d) (N:=N) (L:=L) S)) ∧
      Period.Realized S (formula (d:=d) (N:=N) (L:=L) S) :=
  ⟨diagram S a v h c u.toAccurate (mixed v h e S a c t u),realized S a⟩

end Shard
end HH
