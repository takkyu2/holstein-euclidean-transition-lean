module

public import Holstein.LeakC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} {z : Hops X}

theorem youngC (hw : Budget w D) (a : Allowed z R) (ht : 0 ≤ t) (v : Basis X K → ℂ) :
    t * form (kineticC K w z) v ≤
    4096 * D^2 * (t*R)^2 * size X * squares v + atomicC v / 2 := by
  let d := 128*D*t*R
  have hp := hw.pos
  have hh (e : Edge X) :
      4*D * (t * form (edgeC K e (z e)) v) ≤ d^2*squares v + leakage v e := by
    let g := lengthC (v - keep (clean e) v)
    have b : (d * lengthC v)*g ≤ (d * lengthC v)^2 + g^2 := by nlinarith [sq_nonneg (d*lengthC v-g)]
    rw [mul_pow,length_sq] at b
    have q := mul_le_mul_of_nonneg_left (edge_small a e v)
      (show 0 ≤ 4*D*t by positivity)
    refine le_trans ?_ (b.trans_eq ?_)
    · unfold d g
      linarith only [q]
    · rw [show g^2 = leakage v e from length_sq _]
  have k : 4*D*(t * form (kineticC K w z) v) ≤
      ∑ e, w e * (d^2*squares v + leakage v e) := by
    rw [kineticC,form_sum,Finset.mul_sum,Finset.mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [form_scale,mul_left_comm t,mul_left_comm (4*D)]
    exact mul_le_mul_of_nonneg_left (hh e) (hw.2.1.1 e)
  simp only [mul_add,sum_add_distrib,← sum_mul] at k
  have l := add_le_add (mul_le_mul_of_nonneg_right hw.2.1.total
    (mul_nonneg (sq_nonneg d) (sq_nn v))) (leak_total hw.2.1 v)
  apply le_of_mul_le_mul_left _ (show 0 < 4*D by positivity)
  exact (k.trans l).trans_eq (by unfold d;ring)

def shiftC (K : ℕ) (w : Edge X → ℝ) (t μ : ℝ) (z : Hops X) :=
  t • kineticC K w z + μ • complexify (diagonal total : Op (Basis X K))

def generator (K : ℕ) (w : Edge X → ℝ) (t μ β : ℝ) (z : Hops X) :=
  diagonalC (fun i : Basis X K => β * energy i) + β • shiftC K w t μ z

theorem charge_estimate (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    Control (complexify (diagonal total : Op (Basis X K))) (vol X) := by
  apply control_op
  apply op_complex
  apply Bnd.diag (mul_nonneg (by norm_num) (size_nn _))
  intro s
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => (1:ℝ))
    (fun _ _ => charge_box _)).trans_eq (by rw [sum_const_univ,size_sites,mul_one]))

theorem shift_estimate (hw : Budget w D) (a : Allowed z R) (ht : 0 ≤ t)
    (μ : ℝ) (v : Basis X K → ℂ) :
    form (shiftC K w t μ z) v ≤
      (4096*D^2*(t*R)^2*size X + |μ| * vol X) * squares v + atomicC v / 2 := by
  let M := complexify (diagonal total : Op (Basis X K))
  have b : form (μ • M) v ≤ |μ| * (vol X*squares v) := by
    have i : μ • M = (μ:ℂ) • M := by ext; simp [Complex.real_smul]
    rw [i,← Real.norm_eq_abs,← Complex.norm_real]
    exact (form_smul_le ..).trans (mul_le_mul_of_nonneg_left ((charge_estimate X K).same v)
      (norm_nonneg _))
  rw [shiftC,form_add,form_scale]
  unfold M at b
  linarith only [youngC hw a ht v,b]

theorem form_energy (β : ℝ) (v : Basis X K → ℂ) :
    form (diagonalC (fun i => β * energy i)) v = -(β * atomicC v) := by
  simp only [form_base,atomicC,mul_assoc,Finset.mul_sum]

theorem same_shift (h : K ≤ L) (w : Edge X → ℝ) (z : Hops X) (t μ : ℝ) (x y : Basis X K) :
    shiftC L w t μ z (grow h x) (grow h y) = shiftC K w t μ z x y := by
  simp only [shiftC,Matrix.add_apply,Matrix.smul_apply,same_kineticC,complexify,map_apply,
    diagonal_apply,(grow_inj h).eq_iff]
  rfl

end Product
end HH
