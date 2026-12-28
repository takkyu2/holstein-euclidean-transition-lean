module

public import Holstein.WaveStir
public import Holstein.WaveCompare

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

omit [FiniteDimensional ℝ E] in
theorem well (k : ℝ) (U : E → ℝ) (x v w : E) :
    drift k v w U x = flaw k U (x+v) + base k (x+v-w) := by
  rw [drift,flaw,base,base,norm_sub_sq_real,real_inner_comm w (x+v)]
  ring

omit [FiniteDimensional ℝ E] in
theorem well_shift (t : ∀ y, flaw k V (y-d) - flaw k U y ≤ C)
    (x v w : E) : flux (drift k v w U) x ≤
      ENNReal.ofReal (exp C)*flux (drift k (v-d) (w-d) V) x := by
  rw [flux,flux,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp,well,well,← add_sub_assoc,sub_sub_sub_cancel_right]
  linarith only [t (x+v)]

omit [FiniteDimensional ℝ E] in
theorem well_integral (t : ∀ y, flaw k V (y-d) - flaw k U y ≤ C)
    (l : List E) (x v w : E) : test l (drift k v w U) 1 x ≤
      ENNReal.ofReal (exp C)*test l (drift k (v-d) (w-d) V) 1 x := by
  rw [test_const,test_const]
  exact (over_mono _ (fun y => well_shift t y v w) _).trans_eq
    (congrFun (over_scale _ _ ENNReal.ofReal_ne_top) x)

end Wave
end HH
