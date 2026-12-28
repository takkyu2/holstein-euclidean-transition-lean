module

public import Holstein.WaveSoft
public import Holstein.WaveElastic

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem Penalty.add (p : Penalty I P) (q : Penalty J Q) (e : J ≤ I) :
    Penalty J (fun v => P v + Q v) where
  nn x := add_nonneg (p.nn x) (q.nn x)
  scales s x := by rw [p.scales,q.scales,mul_add]
  same x y h := by rw [p.same _ _ (e h),q.same _ _ h]

theorem cut_charge (f : Lip J U V s) (u : 0 ≤ s)
    (p : Lip ⊤ U V R) (x v : E) :
    |V (x+v)-U (x+v)-(V x-U x)| ≤ s*‖v‖+R*‖cut J v‖ := by
  have y := f x _ (inside J v)
  have r := p (x+J.starProjection v) (cut J v) Submodule.mem_top
  rw [add_assoc,add_comm (J.starProjection v),cut_slice] at r
  have a := mul_le_mul_of_nonneg_left (shrink_proj J v) u
  rw [abs_le] at y r ⊢
  constructor <;> linarith only [a,y.1,y.2,r.1,r.2]

omit [Fintype ι] [Nonempty ι] in
theorem close_cut (f : ∀ i j, Lip J (F i) (F j) s) (u : 0 ≤ s)
    (p : ∀ i, Elastic (F i) k R) (v : E) :
    Close F v (s*‖v‖+(R+R)*‖cut J v‖) :=
  fun i j x => cut_charge (f j i) u ((Lip.symm (p j)).trans (p i)) x v

end Wave
end HH
