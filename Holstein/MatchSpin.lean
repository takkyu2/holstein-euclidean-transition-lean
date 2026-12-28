module

public import Holstein.SectorZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

theorem recovery_sym : recoveryᵀ = recovery := by
  ext ⟨u,v⟩ ⟨x,y⟩
  simp [recovery,and_comm,eq_comm]

theorem recovery_vac (K : ℕ) (s u t v : Bool) :
    J * spinGain K (vac s,vac u) (vac t,vac v) = recovery (s,u) (t,v) := by
  cases s <;> cases u <;> cases t <;> cases v <;>
    simp [spinGain,entryOp,unitM,polPair,vac,recovery] <;> ring

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem spin_sym (w : Edge X → ℝ) (h : ℝ) : (spin w h)ᵀ = spin w h := by
  simp only [spin,transpose_sub,transpose_neg,transpose_sum,transpose_smul,bond_T,recovery_sym,
    diagonal_transpose]

theorem vacuum_recovery (K : ℕ) (e : Edge X) (σ τ : Spins X) :
    J * bond e (spinGain K) (atomGround K σ) (atomGround K τ) = bond e recovery σ τ := by
  change J * bond e (spinGain K) (fillIn (floorTag X K) σ) (fillIn (floorTag X K) τ) = _
  simp only [bond,embed,of_apply,put_filled,(filling _).eq_iff,mul_ite,mul_zero]
  exact if_congr Iff.rfl (recovery_vac ..) rfl

omit [DecidableEq X] in
theorem zero_charge (K : ℕ) (σ : Spins X) : total (atomGround K σ) = axial σ := rfl

omit [DecidableEq X] in
theorem zero_diag (K : ℕ) (σ τ : Spins X) :
    diagonal total (atomGround K σ) (atomGround K τ) = diagonal axial σ τ := by
  simp only [diagonal_apply,(atoms K).eq_iff,zero_charge]

theorem spin_expect (K : ℕ) (v : Vec (Spins X)) (w : Edge X → ℝ) (h : ℝ) :
    let u := spread (atomGround K) v
    ev v (spin w (J*h)) = -(J * points w h u) := by
  let u := spread (atomGround K) v
  have a (e : Edge X) : J * ev u (bond e (spinGain K)) = ev v (bond e recovery) := by
    rw [← ev_smul]
    exact spread_ev (atoms K) (fun i j => vacuum_recovery K e i j) v
  have b : ev u (diagonal total) = ev v (diagonal axial) :=
    spread_ev (atoms K) (zero_diag K) v
  change _ = -(J * points w h u)
  rw [spin,ev_sub,ev_smul]
  have n (R : Op (Spins X)) : ev v (-R) = -(ev v R) := by simp [ev,neg_mulVec]
  rw [n,ev_sum,points,b]
  simp only [ev_smul,← a,Finset.mul_sum,mul_add]
  have turn (e : Edge X) : w e ^ 2 * (J*ev u (bond e (spinGain K))) =
      J * (w e ^ 2 * ev u (bond e (spinGain K))) := mul_left_comm ..
  simp_rw [turn]
  ring

theorem low_score (hw : Budget w D) (v : Vec (Spins X)) (hv : mass v = 1) (h : ℝ)
    {δ : ℝ} (hδ : Bnd (gain K - J • spinGain K) δ) :
    |score w h (spread (fillIn (floorTag X K)) v) + ev v (spin w h)| ≤ δ*D*size X := by
  have eq : J * (h/J) = h := mul_div_cancel₀ _ J_pos.ne'
  have q := points_close hw (h/J) ((spread_mass (atoms K) v).trans hv) hδ
  have p := spin_expect K v w (h/J)
  dsimp only at p
  rw [eq] at p q
  rw [p,← sub_eq_add_neg]
  exact q

end Flow
end HH
