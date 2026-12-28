module

public import Holstein.NeedleMixed
public import Holstein.SourceCoin
public import Holstein.ShardStrong

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

variable {d L N : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t)
open Period
variable {ε : ℝ} (u : Precise S ε)
open Wall Wall.Model Web
variable (x : Tri.Config d N L) (q : Roads d L → ℂ) (w : ℝ)


theorem multimark (v : d ≤ 3) :
    (grid v L).distributed (mob (marks S x w q)) := by
  intro A B g
  refine mob_factor _ (Disjoint.mono_left ((grid v L).extend _) g) ?_
  intro H k J l
  have r := isolated v g
  exact parts _ _ _ _ _ (r.mono (touch_sub _ k) (touch_sub _ l))

def near (q : Roads d L → ℂ) (U : Finset (Sites d L)) :=
  ∀ j, q j ≠ 0 → (streets d L j).1 ∈ U ∧ (streets d L j).2 ∈ U

theorem off {U : Finset (Sites d L)} (m : near q U) {A : Finset (Sites d L)}
    (d₁ : Disjoint A U) :
    mob (marks S x w q) A = (activities (formula S) w x A : ℂ) := by
  have k (B) : mark (streets _ _) S x w B = ↑(real (streets _ _) S x w B) :=
    (real_eq _ _ _ _ _).symm
  refine Eq.trans ?_ (Fold.mob_real k A)
  refine mob_eq fun B r => ?_
  have j : onEdge (streets _ _) B q = 0 := by
    funext i
    by_cases a : (streets _ _ i).1 ∈ B
    · have h : q i = 0 := by
        by_contra s
        exact disjoint_left.mp d₁ (r a) (m i s).1
      simp [onEdge,h]
    simp [onEdge,a]
  rw [marks,share,priced,stage,j]
  change Bend.entry _ _ 0 _ * _ = _
  rw [Bend.idle]
  rfl

def overhead (D : Book ρ₀) (j : ℕ) := (2*(1+cost D j))^j

theorem cost_nn (D : Book ρ₀) (c : 1000000 ≤ D.c) (j : ℕ) : 0 ≤ cost D j := by
  have := Fold.margin_pos c
  have := zero_lt_one.trans_le (bg_ge D)
  unfold cost Fold.toll
  positivity

include v h e a c t u
theorem controlled (k : w ∈ zone (32*S.D.c)) (z : ∀ j, ‖q j‖ ≤ 1/2)
    (U : Finset (Sites d L)) (small : U.card ≤ 4) (m : near q U) (A : Finset (Sites d L)) :
    ‖Net.token dust (mob (marks S x w q)) A‖ ≤
      overhead S.D U.card * Net.ticket dust (activities (formula S) w x) A := by
  refine Net.token_bound _ dust_pos (by linarith [dust_le]) (inflated v h e S a c t u k x)
    (multimark _ x q w v) (cost_nn S.D c _) ?_ U (fun _ _ d => off S x q w m d)
  intro C
  have b : Fold.margin S.D.c ≤ Net.dilute * dust := by
    unfold Fold.margin
    refine mul_le_mul_of_nonneg_left ?_ Net.dilute_pos.le
    have p : Tri.tolerance S.D.c ≤ dust := exp_le_exp.mpr (by linarith)
    linarith [dust_pos]
  exact (mixed v h e S a c t u x _ (Fold.near_tube k) q z U small m C).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Fold.margin_pos c).le b _) (cost_nn S.D c _))

end Needle
end HH
