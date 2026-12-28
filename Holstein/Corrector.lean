module

public import Holstein.ThermalLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

def low (K : ℕ) (v : Vec (Spins X)) := spread (atomGround K) v
def raised (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) := rotate K w *ᵥ low K v
def corrected (K : ℕ) (w : Edge X → ℝ) (t : ℝ) (v : Vec (Spins X)) :=
  low K v + t • raised K w v

theorem low_norm (K : ℕ) (v : Vec (Spins X)) : mass (low K v) = mass v :=
  spread_mass (atoms K) v

theorem low_energy (K : ℕ) (v : Vec (Spins X)) : diagonal energy *ᵥ low K v = 0 := by
  funext i
  rw [mulVec_diagonal,Pi.zero_apply]
  by_cases h : i ∈ Set.range (atomGround K)
  · obtain ⟨σ,rfl⟩ := h
    simp [energy,atomGround,atom,vac]
  · rw [low,spread_off _ h,mul_zero]

theorem low_proj (K : ℕ) (v : Vec (Spins X)) (e : Edge X) :
    bond e (P K) *ᵥ low K v = low K v := by
  funext i
  rw [P,bond_diag,mulVec_diagonal]
  by_cases h : i ∈ Set.range (atomGround K)
  · obtain ⟨σ,rfl⟩ := h
    simp [good,view,atomGround,ok_vac]
  · rw [low,spread_off _ h,mul_zero]

theorem project_ev {I : Type} [Fintype I] {p : Op I} (a : pᵀ = p) {u : Vec I}
    (b : p *ᵥ u = u) (R : Op I) : ev u (p*R*p) = ev u R := by
  rw [ev,← mulVec_mulVec,b,dotProduct_mulVec,← mulVec_transpose,
    transpose_mul,a,← mulVec_mulVec,b,mulVec_transpose,← dotProduct_mulVec]
  rfl

theorem unraise (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    (rotate K w)ᵀ *ᵥ low K v = 0 := by
  have q (e : Edge X) : (JW e (liftOp K))ᵀ *ᵥ low K v = 0 := by
    rw [← low_proj K v e, mulVec_mulVec]
    have a : (JW e (liftOp K))ᵀ * bond e (P K) = 0 := by
      rw [← proj_T e,← transpose_mul,bond_mul_JW,(P_kill K).2,JW_zero,transpose_zero]
    rw [a,zero_mulVec]
  simp only [rotate,transpose_sum,transpose_smul,sum_mulVec,smul_mulVec,q,
    smul_zero,sum_const_zero]

theorem orthogonal (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    low K v ⬝ᵥ raised K w v = 0 := by
  rw [raised,dotProduct_mulVec,← mulVec_transpose,unraise,zero_dotProduct]

theorem action (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    diagonal energy *ᵥ raised K w v = kinetic K w *ᵥ low K v := by
  have q (e : Edge X) : diagonal energy *ᵥ (JW e (liftOp K) *ᵥ low K v) =
      JW e (hop K) *ᵥ low K v := by
    have r := congrArg (fun A => A *ᵥ low K v) (atomic_rotate (K:=K) e)
    simpa only [br,sub_mulVec,← mulVec_mulVec,low_energy,mulVec_zero,sub_zero,low_proj] using r
  simp only [raised,kinetic,rotate,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul,q]

theorem kinetic_vacuum (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    ev (low K v) (kinetic K w) = 0 := by
  rw [kinetic,ev_sum]
  exact sum_eq_zero fun e _ => by
    rw [ev_smul,← project_ev (proj_T e) (low_proj K v e),proj_zero,ev_zero,mul_zero]

theorem second_order (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    ev (low K v) (kinetic K w * rotate K w) = ev (low K v) (bonus K w) := by
  have a (e f : Edge X) :
      ev (low K v) (br (JW e (hop K)) (JW f (liftOp K))) =
        if e = f then ev (low K v) (bond e (gain K)) else 0 := by
    rw [← project_ev (proj_T f) (low_proj K v f),rotated_gain]
    split <;> simp
  have z : ev (low K v) (rotate K w * kinetic K w) = 0 := by
    rw [ev_mul,unraise,zero_dotProduct]
  rw [← sub_zero (ev _ (kinetic K w * _)),← z,← ev_sub,← br]
  simp only [kinetic,rotate,br_sumL,br_sumR,br_smulL,br_smulR,ev_sum,ev_smul,a,
    bonus,mul_ite,mul_zero,Fintype.sum_ite_eq',sq,mul_assoc]

end Flow
end HH
