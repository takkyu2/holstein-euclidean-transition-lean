module

public import Holstein.RootLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}
variable {v : Vec (Spins X)} {b : ℝ}

theorem micro_sym (w : Edge X → ℝ) (h : ℝ) (p : ℝ × ℕ) :
    (microMat w h p)ᵀ = microMat w h p := ham_sym ..

def witness (w : Edge X → ℝ) (h b : ℝ) (v : Vec (Spins X)) (p : ℝ × ℕ) :=
  let z := corrected p.2 w p.1 v
  mass z * exp ((-(b/2) * (ev z (microMat w h p)/p.1^2)) / mass z) -
    (ev z (expRoot w h b p) - ev (low p.2 v) (expRoot w h b p))

theorem witness_bound (h b : ℝ) (hv : mass v = 1) (p : ℝ × ℕ) (w : Edge X → ℝ) :
    witness w h b v p ≤ ev (low p.2 v) (expRoot w h b p) := by
  have z : 0 < mass (corrected p.2 w p.1 v) := by
    rw [normal_mass _ _ _ hv]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (mass_nonneg _))
  have r := root_ray (complete (micro_sym w h p)) (micro_sym w h p) z (b/p.1^2)
  have e (a : ℝ) : -(b / p.1 ^ 2 / 2) * a = -(b/2)*(a/p.1^2) := by ring
  rw [e] at r
  unfold witness expRoot
  dsimp only
  linarith

theorem witness_limit (hw : Budget w D) (h : ℝ) (hb : 0 < b) (hv : mass v = 1) :
    Tendsto (witness w h b v) joint (𝓝 (exp (-(b/2) * ev v (spin w h)))) := by
  have a := correction_mass hw hv
  have e := ((trial_energy hw hv h).const_mul (-(b/2))).div a one_ne_zero
  have r := (a.mul e.rexp).sub (root_change hw h hb hv)
  rw [div_one,one_mul,sub_zero] at r
  exact r

def overlap (w : Edge X → ℝ) (h b : ℝ) (p : ℝ × ℕ) :=
  let V := frame (spin w h)
  ∑ σ, weight (spin w h) V (b/2) σ * witness w h b (V σ) p

theorem overlap_limit (hw : Budget w D) (h : ℝ) (hb : 0 < b) :
    Tendsto (overlap w h b) joint (𝓝 (Z (spin w h) (frame (spin w h)) b)) := by
  have a := (complete (spin_sym w h)).1
  let V := frame (spin w h)
  have q (i) : Tendsto (fun p => weight (spin w h) V (b/2) i * witness w h b (V i) p)
      joint (𝓝 (weight (spin w h) V b i)) := by
    rw [← weight_sq (spin w h) V b i, sq]
    exact (witness_limit hw h hb (a.mass_eq i)).const_mul _
  exact tendsto_finsetSum univ fun i _ => q i

def root0 (w : Edge X → ℝ) (h b : ℝ) (K : ℕ) :=
  pad (atomGround K) (root (spin w h) (frame (spin w h)) b)

theorem overlap_bound (w : Edge X → ℝ) (h b : ℝ) (p : ℝ × ℕ) :
    overlap w h b p ≤ hs (root0 w h b p.2) (expRoot w h b p) := by
  rw [root0,pad_hs (atoms _),root,hs_mix]
  have a := (complete (spin_sym w h)).1
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (weight_pos ..).le
  have q := witness_bound h b (a.mass_eq i) p w
  rw [low,spread_ev (atoms _) (A:=(expRoot w h b p).submatrix (atomGround p.2)
    (atomGround p.2)) (fun _ _ => rfl)] at q
  exact q

def distance (w : Edge X → ℝ) (h b : ℝ) (p : ℝ × ℕ) :=
  ∑ i, mass (root0 w h b p.2 i - expRoot w h b p i)

theorem root_convergence (hw : Budget w D) (h : ℝ) (hb : 0 < b) :
    Tendsto (distance w h b) joint (𝓝 0) := by
  have u := (complete (spin_sym w h)).1
  let C := Z (spin w h) (frame (spin w h)) b
  have g := ((Z_limit hw h hb).const_add C).sub ((overlap_limit hw h hb).const_mul 2)
  rw [show C + Z (spin w h) (frame (spin w h)) b - 2*Z (spin w h) (frame (spin w h)) b = 0
    by unfold C; ring] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun p => sum_nonneg fun _ _ => mass_nonneg _) ?_
  intro p
  have a := (complete (micro_sym w h p)).1
  change distance w h b p ≤ C + jointZ w h b p - 2*overlap w h b p
  rw [distance,hs_sub,root0,pad_mass (atoms _),root_mass u,expRoot,root_mass a]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (overlap_bound w h b p) (by norm_num)) _

end Flow
end HH
