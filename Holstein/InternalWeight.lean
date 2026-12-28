module

public import Holstein.Isolated

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Layer

open Matrix Heat Flow Macro

variable {d m L : ℕ} [NeZero m] [NeZero L]
    {β t h c : ℝ}

open Z8

def intra (d m L : ℕ) (e : Edge (Index d m L)) : ℝ :=
  if e.2.1 = e.1.1 then 1 else 0

theorem spin_intra (d m L : ℕ) (h : ℝ) :
    Flow.spin (intra d m L) h = islands (Z8.Box d L) (Fin m) h := by
  rw [Flow.spin,islands]
  congr 2
  simp only [Fintype.sum_prod_type,intra,ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,ite_smul,one_smul,zero_smul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rfl

theorem within_cell (x y : Index d m L) (p : y.1=x.1) : wire d m L (x,y) = 1 := by
  refine (wire_one ..).mpr ⟨.inl (y.2-x.2),?_⟩
  ext
  · simp [offset,p]
  · simp [offset]

theorem extra (e : Edge (Index d m L)) :
    |wire d m L e ^ 2 - intra d m L e ^ 2| = wire d m L e - intra d m L e := by
  unfold intra
  split
  · next p => rw [within_cell _ _ p];norm_num
  · rcases binary e with h|h <;> norm_num [h]

theorem total_extra (a : 3 ≤ L) (x : Index d m L) :
    ∑ y, |wire d m L (x,y) ^ 2 - intra d m L (x,y) ^ 2| = 2*(d:ℝ) := by
  simp only [extra,sum_sub_distrib,degree_sum a]
  have g : ∑ y, intra d m L (x,y) = (m:ℝ) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [intra]
  rw [g]
  ring

end Layer
end HH
