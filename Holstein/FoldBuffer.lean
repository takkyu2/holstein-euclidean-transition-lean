module

public import Holstein.FoldBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

variable {P : Type} [Fintype P]

def padLeft (p : P → ℂ) (a : Side P) : Side (P × Bool) where
  state := a.state
  bulk := a.bulk
  arm i := (if i.2 then (√(2-‖p i.1‖^2) : ℂ) else conj (p i.1)) • a.arm i.1
  probe := a.probe

def padRight (b : Side P) : Side (P × Bool) where
  state := b.state
  bulk := b.bulk
  arm i := if i.2 then 0 else b.arm i.1
  probe := b.probe

theorem twin_smul {I J : Type} (x y : ℂ) (A : COp I) (B : COp J) :
    twin (x • A) (y • B) = (conj x*y) • twin A B := by
  ext i j
  simp only [twin,of_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  ring

theorem twin_void {I J : Type} (A : COp I) :
    twin A (0:COp J) = 0 := by ext;simp [twin]

theorem twin_scalar {I J : Type} (x : ℂ) (A : COp I) (B : COp J) :
    twin (conj x • A) B = x • twin A B := by
  simpa using twin_smul (conj x) 1 A B

theorem pad_origin (a b : Side P) :
    pairTrace (padRight a) (padRight b) = pairTrace a b := by
  have e : seam (padRight a) (padRight b) = seam a b := by
    rw [seam,Fintype.sum_prod_type,seam]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [padRight,↓reduceIte,
      Bool.false_eq_true,twin_void]
    exact zero_add _
  rw [pairTrace,pairTrace,join,e];rfl

theorem pad_cross (p : P → ℂ) (a b : Side P) :
    seam (padLeft p a) (padRight b) = ∑ i, p i • twin (a.arm i) (b.arm i) := by
  rw [seam,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [padLeft,padRight,↓reduceIte,
    Bool.false_eq_true,twin_void,twin_scalar]
  exact zero_add _

end Fold
end HH
