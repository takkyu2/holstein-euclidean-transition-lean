module

public import Holstein.HoppingForm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} {z : Hops X}

def geometric (X : Type) [Fintype X] (b : ℝ) := exp (4*((b+1)/b)*vol X)

theorem traceZ_le (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) (p : 0 < β) :
    traceZ (fun i : Basis X K => β * energy i) 1 ≤ geometric X β := by
  simpa only [geometric,traceZ,neg_mul,one_mul] using Heat.atom_Z X (Heat.geom_high p) K

def chargeCost (X : Type) [Fintype X] (D R t μ : ℝ) :=
  4096*D^2*(t*R)^2*size X + |μ| * vol X

theorem form_generator (hw : Budget w D) (a : Allowed z R) (ht : 0 ≤ t) (hb : 0 ≤ β)
    (μ : ℝ) (v : Basis X K → ℂ) :
    form (generator K w t μ β z) v ≤
      -(∑ i, β/2 * energy i * ‖v i‖^2) + β * chargeCost X D R t μ * squares v := by
  rw [generator,form_add,form_energy,form_scale,← form_base,form_energy]
  unfold chargeCost
  linarith only [mul_le_mul_of_nonneg_left (shift_estimate hw a ht μ v) hb]

theorem heat_bound (hw : Budget w D) (a : Allowed z R) (ht : 0 ≤ t) (hb : 0 < β)
    (μ : ℝ) {F : COp (Basis X K)} (p : UnitBound F) :
    ‖trace (F * NormedSpace.exp (generator K w t μ β z))‖ ≤
      exp (β * chargeCost X D R t μ) * geometric X (β/2) := by
  have g := trace_bound _ p (form_generator hw a ht hb.le μ)
  exact g.trans (mul_le_mul_of_nonneg_left (traceZ_le X K (by positivity)) (exp_pos _).le)

theorem low_temperature (hw : Budget w D) (a : Allowed z R) (ht : 0 < t) (hb : 2 ≤ β)
    (H : ℝ) {F : COp (Basis X K)} (p : UnitBound F) :
    ‖trace (F * NormedSpace.exp (generator K w t (t^2*H) β z))‖ ≤
      exp ((β*t^2*(2048*D^2*R^2+|H|)+8)*vol X) := by
  have h : 0 < β := by linarith
  refine (heat_bound hw a ht.le h _ p).trans ?_
  rw [geometric,← exp_add,exp_le_exp,chargeCost,abs_mul,abs_of_nonneg (sq_nonneg t)]
  have l : (β/2+1)/(β/2) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold vol
  linarith only [mul_le_mul_of_nonneg_right l (size_nn X)]

omit [Fintype X] [DecidableEq X] in
theorem half_angle (A : Edge X → ℝ) :
    Allowed (fun e => Bridge.half (A e)) 1 :=
  ⟨zero_le_one,fun e r => (Bridge.half_norm (A e) r).le⟩

theorem no_phase (K : ℕ) (w : Edge X → ℝ) (t μ β : ℝ) :
    generator K w t μ β (fun _ _ => 1) = (-β) • complexify (ham K w t μ) := by
  rw [generator,shiftC,unmoved_sum]
  ext i j
  simp only [ham,complexify,map_apply,diagonalC,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,diagonal_apply,Complex.real_smul,smul_eq_mul]
  split <;> push_cast <;> ring

end Product
end HH
