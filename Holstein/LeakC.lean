module

public import Holstein.DirectedC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} {z : Hops X}

def clean (e : Edge X) (x : Basis X K) := good (view e x) ≠ 0

theorem clean_zero (z : Bool → ℂ) (e : Edge X) (i j : Basis X K)
    (g : clean e i) (h : clean e j) : edgeC K e z i j = 0 := by
  have a (r γ : Bool) : JW e (Bridge.inbound K r γ) i j = 0 := by
    by_contra k
    have b := (JW_ne k).2
    rw [good_vac g,good_vac h] at b
    cases r <;> simp [Bridge.inbound,directed,electron_single,tensor,ionize,unitM,vac] at b
  simp [edgeC,Matrix.sum_apply,complexify,a]

def leakage (v : Basis X K → ℂ) (e : Edge X) := squares (v - keep (clean e) v)
def atomicC (v : Basis X K → ℂ) := ∑ i, energy i * ‖v i‖^2

theorem real_leak (v : Basis X K → ℂ) (e : Edge X) :
    leakage v e = Leak (fun i => (v i).re) e + Leak (fun i => (v i).im) e := by
  rw [leakage,expand]
  have a (f : ℂ → ℝ) (h : f 0 = 0) :
      (fun i => f ((v - keep (clean e) v) i)) =
      (1 - bond e (P K)) *ᵥ fun i => f (v i) := by
    funext i
    rw [Pi.sub_apply,sub_mulVec,Pi.sub_apply,one_mulVec,P,bond_diag,mulVec_diagonal]
    rcases good_cases (view e i) with k|k <;> simp [keep,clean,k,h]
  rw [a Complex.re Complex.zero_re,a Complex.im Complex.zero_im]
  rfl

theorem real_cost (v : Basis X K → ℂ) :
    atomicC v = cost (fun i => (v i).re) + cost (fun i => (v i).im) := by
  simp only [atomicC,energy,cost_formula,Complex.sq_norm,Complex.normSq_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem leak_total (h : Rows w D) (v : Basis X K → ℂ) :
    ∑ e, w e * leakage v e ≤ 2*D*atomicC v := by
  simp only [real_leak,mul_add,sum_add_distrib,real_cost]
  exact add_le_add (h.leak _) (h.leak _)

theorem edge_small (a : Allowed z R) (e : Edge X) (v : Basis X K → ℂ) :
    form (edgeC K e (z e)) v ≤ 32 * R * lengthC v * lengthC (v - keep (clean e) v) := by
  have k := ses_zero (clean e) (edge_bound K a e) (clean_zero (z e) e) v
  rw [show 2*(16*R) = 32*R by ring] at k
  exact (Complex.re_le_norm _).trans k

theorem kinetic_control (hw : Budget w D) (a : Allowed z R) (K : ℕ) :
    Control (kineticC K w z) (16*R*(D*size X)) := by
  have g (e : Edge X) :
      Control (w e • edgeC K e (z e)) (w e * (16 * R)) := by
    have i : w e • edgeC K e (z e) = (w e:ℂ) • edgeC K e (z e) := by
      ext; simp [Complex.real_smul]
    rw [i]
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.2.1.1 e)] using
      (edge_bound K a e).scale (w e:ℂ)
  refine (Control.sum (s:=univ) fun e _ => g e).mono ?_
  rw [← sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hw.2.1.total (mul_nonneg (by norm_num) a.1)

end Product
end HH
