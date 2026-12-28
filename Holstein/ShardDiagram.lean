module

public import Holstein.ShardGrid
public import Holstein.LocalTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {d L N : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L)
    (S : Run) (x : Tri.Config d N L)
open Period


open Wall.Model

theorem diagram (a : 2 ≤ d) (v : d ≤ 3) (h : 3 ≤ L) (c : 1000000 ≤ S.D.c)
    {ε : ℝ} (u : Accurate S ε)
    (r : ∀ y : Tri.Config d N L, ∀ i ∈ Fold.tube S.D.c, ∀ C,
      ‖mob (mark (streets d L) S y i) C‖ ≤ Fold.margin S.D.c ^ C.card) :
    Gas.Diagram S.D.c v (activities (formula (d:=d) (N:=N) (L:=L) S)) := by
  have p (y : Tri.Config d N L) (i : ℂ) (k : i ∈ Fold.tube S.D.c) :
      Valid (streets d L) S (tone S y i) :=
    valid u (street_neat d h) (in_radius S y k)
  have q (y : Tri.Config d N L) :=
    Fold.finite_field (f:=mark (streets d L) S y) (g:=real (streets d L) S y) c
      (fun A => analytic _ A S y (p y)) (fun t _ A => (real_eq _ A S y t).symm)
      (fun t _ => Shard.blank _ _ _ t) (r y)
  refine Gas.decompose v _ (fun t _ y => Shard.blank _ S y t)
    (fun t _ y A B e => parts _ _ S y t (isolated v e))
    (fun t _ y w C e => around S y v t C e)
    (fun t _ y => half _ S y t)
    (fun t _ y => exchange _ S y t)
    (fun t _ y i => relocate S y a t i)
    (fun t l y => (q y).1 t l)
    (fun t l s j y => (q y).2 t l s j)

end Shard
end HH
