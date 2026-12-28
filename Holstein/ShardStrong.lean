module

public import Holstein.ShardMixed
public import Holstein.OppositeJoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

open Period Wall Wall.Model

variable {ρ₀ : Option Bool}
variable {d N L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t) {ε : ℝ}
    (u : Precise S ε) {l : ℝ} (z : l ∈ zone (32*S.D.c)) (x : Tri.Config d N L)

include v h e a c t u z in
theorem activity (A : Finset (Sites d L)) :
    |activities (formula S) l x A| ≤ (Net.dilute * Web.dust) ^ A.card := by
  have m : Fold.margin S.D.c ≤ Net.dilute * Web.dust := by
    unfold Fold.margin
    refine mul_le_mul_of_nonneg_left ?_ Net.dilute_pos.le
    have p : Tri.tolerance S.D.c ≤ Web.dust := exp_le_exp.mpr (by linarith)
    linarith [Web.dust_pos]
  change |mob (real (streets d L) S x l) A| ≤ _
  have k (B) : mark (streets d L) S x l B = ↑(real (streets d L) S x l B) :=
    (real_eq _ _ _ _ _).symm
  rw [← Real.norm_eq_abs,← Complex.norm_real,← Fold.mob_real k]
  exact (mixed v h e S a c t u x _ (Fold.near_tube z) A).trans
    (pow_le_pow_left₀ (Fold.margin_pos c).le m _)

include v h e a c t u z in
theorem light : (grid v L).Light (activities (formula S) l x) := by
  refine ⟨(mob_empty _).trans (blank _ _ _ _),?_,fun A =>
    (activity v h e S a c t u z x A).trans (pow_le_pow_left₀
      (mul_nonneg Net.dilute_pos.le Web.dust_pos.le)
      (mul_le_of_le_one_right Net.dilute_pos.le (by linarith [Web.dust_le])) _)⟩
  intro A B g
  refine mob_factor _ (Disjoint.mono_left ((grid v L).extend _) g)
    (fun I p J q => parts _ _ _ _ _ (isolated v ?_))
  exact Disjoint.mono (biUnion_subset_biUnion_of_subset_left (grid v L).stars p) q g

include v h e a c t u z in
theorem inflated : (grid v L).Light (Net.inflate Web.dust (activities (formula S) l x)) :=
  Net.light_inflate (light v h e S a c t u z x) Web.dust_pos (activity v h e S a c t u z x)

theorem richer {d N L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Run) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t) {ε : ℝ}
    (u : Precise S ε) :
    Tri.Rich S.D.c v (activities (formula (d:=d) (N:=N) (L:=L) S)) ∧
      Period.Realized S (formula (d:=d) (N:=N) (L:=L) S) := by
  obtain ⟨g,r⟩ := periodic (N:=N) v h e S a c t u
  exact ⟨⟨g,fun _ y => inflated v h e S a c t u y⟩,r⟩

end Shard
end HH
