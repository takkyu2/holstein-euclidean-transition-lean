module

public import Holstein.MaskForm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ}

/-- Independent multipliers in the two directions. The physical half angles
are a specialization, including the direction reversal on the other sublattice. -/
abbrev Hops (X : Type) := Edge X → Bool → ℂ

def edgeC (K : ℕ) (e : Edge X) (z : Bool → ℂ) : COp (Basis X K) :=
  ∑ r : Bool, ∑ γ : Bool, z r • complexify (JW e (Bridge.inbound K r γ))

def kineticC (K : ℕ) (w : Edge X → ℝ) (z : Hops X) : COp (Basis X K) :=
  ∑ e, w e • edgeC K e (z e)

def Allowed (z : Hops X) (R : ℝ) : Prop := 0 ≤ R ∧ ∀ e r, ‖z e r‖ ≤ R

theorem inbound_bound (K : ℕ) (r γ : Bool) : Bnd (Bridge.inbound K r γ) 4 := by
  have h : Bnd (electronOp K (annihilator γ)) 2 := by
    rw [electron_single]
    simpa [one_add_one_eq_two] using ((ionize_bound K false γ).T.add ((ionize_bound K true (!γ)).smul (sign γ)))
  have i : Bnd (directed K γ) 4 := by
    have a : Bnd (diagonal (fun x : Ion K => sign x.1.1)) 1 :=
      Bnd.diag zero_le_one fun x => (sign_abs _).le
    exact ((h.T.mul a).tensor' h).mono (by norm_num)
  cases r
  · exact i
  · exact i.T

theorem edge_bound (K : ℕ) {z : Hops X} (a : Allowed z R) (e : Edge X) :
    Control (edgeC K e (z e)) (16*R) := by
  have p (r γ : Bool) :
      Control (z e r • complexify (JW e (Bridge.inbound K r γ))) (R*4) :=
    ((control_op (op_complex ((inbound_bound K r γ).JW' e))).scale _).mono
      (mul_le_mul_of_nonneg_right (a.2 e r) (by norm_num))
  have g := Control.sum (s:=univ) (fun r _ => Control.sum (s:=univ) (fun γ _ => p r γ))
  exact g.mono (by simp; linarith)

theorem same_inbound (h : K ≤ L) (r γ : Bool) (x y : Duo K) :
    Bridge.inbound L r γ (wideDuo h x) (wideDuo h y) = Bridge.inbound K r γ x y := by
  cases r <;> simp only [Bridge.inbound,ite_true,Bool.false_eq_true,ite_false,directed,
    electron_single,Matrix.transpose_apply,tensor,Matrix.of_apply,Matrix.mul_diagonal,
    Matrix.add_apply,Matrix.smul_apply,wideDuo,same_ionize] <;> rfl

theorem same_edge (h : K ≤ L) (e : Edge X) (z : Bool → ℂ) (x y : Basis X K) :
    edgeC L e z (grow h x) (grow h y) = edgeC K e z x y := by
  have hv (x : Basis X K) : view e (grow h x) = wideDuo h (view e x) := rfl
  simp only [edgeC,Matrix.sum_apply,Matrix.smul_apply,complexify,map_apply,
    JW,diagonal_mul,bond,embed,of_apply,same_put,(grow_inj h).eq_iff]
  simp only [hv,same_inbound]
  rfl

theorem unmoved (K : ℕ) (e : Edge X) :
    edgeC K e (fun _ => 1) = complexify (JW e (hop K)) := by
  ext x y
  simp only [edgeC,one_smul,Matrix.sum_apply,complexify,map_apply,JW,diagonal_mul,bond,
    embed,of_apply,hopping,Fintype.sum_bool,Bridge.inbound,ite_true,Bool.false_eq_true,
    ite_false,Matrix.add_apply]
  split <;> push_cast <;> ring

theorem same_kineticC (h : K ≤ L) (w : Edge X → ℝ) (z : Hops X) (x y : Basis X K) :
    kineticC L w z (grow h x) (grow h y) = kineticC K w z x y := by
  simp only [kineticC,Matrix.sum_apply,Matrix.smul_apply,same_edge]

theorem unmoved_sum (K : ℕ) (w : Edge X → ℝ) :
    kineticC K w (fun _ _ => 1) = complexify (kinetic K w) := by
  ext x y
  simp [kineticC,unmoved,kinetic,complexify,Matrix.sum_apply,Complex.real_smul]

end Product
end HH
