module

public import Holstein.GlowRestrict
public import Holstein.GlowCurl

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}
variable {F : Field d L}

theorem quarter (a : 1 ≤ d) (b : d ≤ 3) (h : 4*(zoom*r+1)<L) (j : 1 ≤ r)
    {A : Finset (Roads d L)} (u : A ⊆ box z r)
    (g : ∀ y, sep y z ≤ zoom*r+1 → div F y = 0)
    (c : ∀ y, sep y z ≤ zoom*r+1 → ∀ i j, curl F y i j = 0) :
    ‖limitTo A F‖ ≤ ‖F‖/4 := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (box_norm u F).trans ?_
  rw [div_pow,field_norm]
  have q (i : Fin d) : localSum (fun x => F (x,i)^2) z r ≤
      (1/16)*∑ x, F (x,i)^2 :=
    small a b h j (F:=fun x => F (x,i)) fun x v =>
      harmonic g c (by omega) v.le i
  refine (sum_le_sum (s:=univ) fun i _ => q i).trans_eq ?_
  rw [← mul_sum];ring

end Glow
end HH
