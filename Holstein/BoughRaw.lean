module

public import Holstein.BoughPrice
public import Holstein.BoughTurn

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V} (x : E → ℝ)

theorem unity : bare g ∅ S z q = 1 := by
  have e : touch g ∅ = ∅ := by simp [touch]
  rw [bare,due,e,blank g ∅ ∅ S z q (by simp),raw_empty,prod_empty,mul_one]

theorem multiply (d : Disjoint (touch g A) (touch g B)) :
    bare g (A ∪ B) S z q = bare g A S z q * bare g B S z q := by
  rw [bare,bare,bare,due,due,due,parts _ _ _ _ _ d,touch_add,prod_union d,mul_mul_mul_comm]

theorem whole [Fintype V] (h : Covers g) :
    bare g univ S z q = Bend.entry S g q z * ∏ i, toll g S.D z q i := by
  rw [bare,due,show touch g univ = univ by simp [touch],whole_entry _ _ _ _ h]

theorem value (v : ℝ) (h : ∀ i, (z i).tilt = (v:ℂ)) :
    ((bare g A S z (fun i => (x i : ℂ))).re:ℂ) = bare g A S z (fun i => (x i:ℂ)) := by
  apply Complex.conj_eq_iff_re.mp
  rw [bare,due,map_mul,draw,Sprig.real S (edge g A (touch g A)) (tags g A (touch g A) z)
    (v:=v) (fun i => h (owner g i.1)) (fun i => x i)]
  simp only [toll,price_real,← Complex.ofReal_neg,← Complex.ofReal_exp,map_prod,Complex.conj_ofReal]

theorem symmetry (v : ℝ) (h : ∀ i, (z i).tilt = (v:ℂ)) (a : ∀ i, (z i).angle = 0) :
    bare g A S z (fun i => ((-x i:ℝ):ℂ)) = bare g A S z (fun i => (x i:ℂ)) := by
  let e := edge g A (touch g A)
  let y := tags g A (touch g A) z
  have k : Join.mirror ∘ y = y := by
    funext i
    change Join.mirror (z (owner g i.1)) = _
    simp [y,tags,Join.mirror,a,h]
    rw [← h (owner g i.1),← a (owner g i.1)]
  have t := Bend.reversal S e (fun i => (x i:ℂ)) y (v:=v) (fun i => h _)
  rw [k] at t
  rw [bare,bare,due,due]
  exact congrArg₂ (· * ·) (by simp only [Complex.ofReal_neg];exact t)
    (prod_congr rfl fun i _ => by simp [toll,price])

end Bough
end HH
