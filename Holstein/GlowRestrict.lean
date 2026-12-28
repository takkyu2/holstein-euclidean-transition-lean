module

public import Holstein.GlowField
public import Holstein.GlowIterate

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}
variable {F : Field d L}

def limitTo (A : Finset (Roads d L)) (F : Field d L) :=
  vec (fun e => if e ∈ A then F e else 0)

def box (z : Sites d L) (r : ℕ) : Finset (Roads d L) := univ.filter fun e => sep e.1 z ≤ r

omit [NeZero L] in
theorem val_on {A : Finset (Roads d L)} {e : Roads d L} (u : e ∈ A) :
    limitTo A F e = F e := ite_eq_left u

omit [NeZero L] in
theorem val_off {A : Finset (Roads d L)} {e : Roads d L} (u : e ∉ A) :
    limitTo A F e = 0 := ite_eq_right u

omit [NeZero L] in
theorem part_sq (A : Finset (Roads d L)) (F : Field d L) :
    ‖limitTo A F‖^2 = ∑ e ∈ A, (F e)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,limitTo,vec_eval,Real.norm_eq_abs,sq_abs]
  simp [ite_pow]

omit [NeZero L] in
theorem box_norm {A : Finset (Roads d L)} (h : A ⊆ box z r) (F : Field d L) :
    ‖limitTo A F‖^2 ≤ ∑ i, localSum (fun x => F (x,i)^2) z r := by
  rw [part_sq]
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans_eq ?_
  rw [box,sum_filter,Fintype.sum_prod_type,sum_comm]
  simp [localSum,mask]

end Glow
end HH
