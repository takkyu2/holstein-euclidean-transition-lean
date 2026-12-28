module

public import Holstein.TrialLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {I : Type} [Fintype I] [DecidableEq I] {M R : Op I}

theorem root_bnd (M : Op I) (a : Ortho R) (β : ℝ) :
    Bnd (root M R β) (√(Z M R β)) := by
  have q := root_mass a M β
  rw [← q]
  refine Bnd.of_sq (sqrt_nonneg _) fun v => ?_
  have z : 0 ≤ ∑ i, mass (root M R β i) := sum_nonneg (fun _ _ => mass_nonneg _)
  rw [sq_sqrt z,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← len_sq (root M R β i),← len_sq v,← mul_pow]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cs ..) _

theorem root_ray (h : Resolves M R) (a : Mᵀ = M) {v : Vec I} (hv : 0 < mass v) (β : ℝ) :
    mass v * exp (-(β/2)*ev v M / mass v) ≤ ev v (root M R β) := by
  have r := root_lower h a (normalize v hv) β
  rw [ev_scale,ev_scale,inv_pow,len_sq] at r
  rw [mul_comm,← le_div_iff₀ hv]
  simpa only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using r

omit [DecidableEq I] in
theorem effect {c : ℝ} (h : Bnd M c) (v u : Vec I) :
    |ev v M - ev u M| ≤ c*len (v-u)*(len v+len u) := by
  rw [show ev v M - ev u M = (v-u) ⬝ᵥ (M *ᵥ v) + u ⬝ᵥ (M *ᵥ (v-u)) by
    rw [ev,ev,sub_dotProduct,mulVec_sub,dotProduct_sub];ring]
  exact (abs_add_le ..).trans ((add_le_add (h.test _ _) (h.test _ _)).trans_eq (by ring))

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}
variable {v : Vec (Spins X)} {b : ℝ}

def expRoot (w : Edge X → ℝ) (h b : ℝ) (p : ℝ × ℕ) :=
  root (microMat w h p) (frame (microMat w h p)) (b/p.1^2)

def jointZ (w : Edge X → ℝ) (h b : ℝ) (p : ℝ × ℕ) :=
  Z (microMat w h p) (frame (microMat w h p)) (b/p.1^2)

theorem Z_limit (hw : Budget w D) (h : ℝ) (hb : 0 < b) :
    Tendsto (jointZ w h b) joint (𝓝 (Z (spin w h) (frame (spin w h)) b)) := by
  unfold jointZ
  simpa only [logZ,Real.exp_log (Z_pos ..)] using (joint_log hw h hb).rexp

theorem lift_distance (hw : Budget w D) (hv : mass v = 1) :
    Tendsto (fun p => len (corrected p.2 w p.1 v - low p.2 v)) joint (𝓝 0) := by
  have g : Tendsto (fun p => |p.1| * (16*D*size X)) joint (𝓝 0) := by
    simpa using (vanishes.abs.mul_const (16*D*size X))
  apply squeeze g
  filter_upwards with p
  rw [abs_of_nonneg (len_nonneg _),corrected,add_sub_cancel_left,len_smul]
  exact mul_le_mul_of_nonneg_left (((rotation_bound hw p.2).2 (low p.2 v)).trans_eq
    (by rw [len_one ((low_norm p.2 v).trans hv),mul_one])) (abs_nonneg _)

theorem root_change (hw : Budget w D) (h : ℝ) (hb : 0 < b) (hv : mass v = 1) :
    Tendsto (fun p => ev (corrected p.2 w p.1 v) (expRoot w h b p) -
      ev (low p.2 v) (expRoot w h b p)) joint (𝓝 0) := by
  have g := ((Z_limit hw h hb).sqrt.mul (lift_distance hw hv)).mul
    ((correction_mass hw hv).sqrt.add_const 1)
  rw [mul_zero,zero_mul] at g
  refine squeeze g (Eventually.of_forall fun p => ?_)
  have q := effect (root_bnd (microMat w h p) (complete (ham_sym p.2 w p.1 (p.1^2*h))).1 (b/p.1^2))
    (corrected p.2 w p.1 v) (low p.2 v)
  rw [len_one ((low_norm p.2 v).trans hv)] at q
  exact q

end Flow
end HH
