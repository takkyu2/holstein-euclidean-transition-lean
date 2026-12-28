module

public import Holstein.DrumMask
public import Holstein.DrumCombine
public import Holstein.TrunkScheme

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}

def patch (n : ℕ) := 2 * radius (innerR n) (Grove.count n)
def cloud (n : ℕ) := 256 * patch n

theorem patch_eq (n : ℕ) : patch n = 2^(1016*n+1) := by
  rw [patch,radius,innerR,Grove.count,← pow_add,← pow_succ']
  congr 1;omega

theorem patch_pos (n : ℕ) : 1 ≤ patch n := by rw [patch_eq];exact Nat.one_le_two_pow

theorem patch_small (h : 0 < n) : patch n ≤ outer n := room h

theorem cloud_bound (h : 64 ≤ n) :
    (2*cloud n+1)*2^(2*n+10) ≤ outer n := by
  have g : 2*cloud n+1 ≤ 2^(1016*n+11) := by
    have r : 2^(1016*n+11) = 2^(1016*n+1)*1024 := by
      rw [show 1016*n+11 = (1016*n+1)+10 by omega,pow_add];rfl
    have e := patch_pos n
    rw [cloud,patch_eq,r]
    rw [patch_eq] at e;omega
  refine (Nat.mul_le_mul_right _ g).trans ?_
  rw [← pow_add,outer]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cloud_small (h : 64 ≤ n) : cloud n ≤ outer n := by
  have g := Nat.mul_le_mul_left (2*cloud n+1) (Nat.one_le_two_pow (n:=2*n+10))
  rw [mul_one] at g
  exact le_trans (by omega) (g.trans (cloud_bound h))

theorem outer_one (n : ℕ) : 1 ≤ outer n := Nat.one_le_two_pow

theorem outer_step (n : ℕ) : outer (n+1) = 2^1024 * outer n := by
  rw [outer,outer,Nat.mul_succ,add_comm,pow_add]

set_option exponentiation.threshold 2048 in
theorem outer_gap (n : ℕ) : 2*outer n ≤ outer (n+1) := by
  rw [outer_step]
  exact Nat.mul_le_mul_right _ (le_trans (show 2 ≤ 2^1 by decide)
    (Nat.pow_le_pow_right (by decide) (by decide)))

structure Layout (p : List (Token 2 L)) : Prop where
  order : p.Pairwise Before
  size : ∀ a ∈ p, 2*outer a.n+1 < L
  rank : ∀ a ∈ p, 64 ≤ a.n
  mid : ∀ a ∈ p, a.z ∈ a.core

theorem layout_of {q : Loop.Tile 2 L ℤ}
    (w : Trunk.Scheme b k q F X p Y) : Layout p := by
  refine ⟨w.plan.order,fun a u => (w.parts a u).good.small,?_,fun a u => (w.parts a u).good.center⟩
  intro a u
  rw [(w.parts a u).grade]
  obtain ⟨_,_,m⟩ := (Trunk.rank_ok b (Trunk.load q) a.core).2
  omega

end Drum
end HH
