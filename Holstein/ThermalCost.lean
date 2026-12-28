module

public import Holstein.Price

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem mean_cost (hw : Budget w D) (hh : |h| ≤ D)
    (hs : s ∈ Set.Icc 0 (t^2)) (hx : x ∈ Set.Icc 0 t)
    (hb : 4 ≤ β) (hg : 1 ≤ β*t^2*D) (u : Resolves (flow K w s h x) U) :
    (∑ i, Heat.prob (flow K w s h x) U β i * cost (U i)) ≤
      41000*D^2*t^2*size X := by
  let M := flow K w s h x
  have ha : Mᵀ = M := flow_T ..
  have p : 0 < β := by linarith
  have low : -β * bound D t X ≤ logZ M β := by
    rw [value ha u,Real.le_log_iff_exp_le (Z_pos ..)]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (trial_cost hw hh hs hx K)
      (by linarith : -β ≤ 0))).trans (bottom_Z ha u β)
  have comp := variational ha u β 1 (diagonal energy) (diagonal_transpose _)
  have line (i) : 1 * ev (U i) (diagonal energy) - β * ev (U i) M ≤
      (1-β/2)*cost (U i) + β*bound D t X := by
    rw [one_mul,← cost]
    linarith only [mul_le_mul_of_nonneg_left (expense hw hh hs hx (u.1.mass_eq i)) p.le]
  have hi := comp.trans (linear (fun i => (prob_pos M U β i).le) (prob_sum M U β) line)
  have nt : 0 ≤ ∑ i, Heat.prob M U β i * cost (U i) :=
    sum_nonneg fun i _ => mul_nonneg (prob_pos ..).le (cost_nonneg _)
  have lag : size X ≤ β * D^2 * t^2 * size X := by
    have a := one_le_mul_of_one_le_of_one_le hg hw.1
    exact le_mul_of_one_le_left (size_nn _) (by linarith only [a])
  unfold bound at hi low
  apply le_of_mul_le_mul_left _ p
  linarith only [low,hi,energy_log X K,mul_nonneg (sub_nonneg.mpr hb) nt,
    lag,size_nn X]

def localRate (D : ℝ) := 32*D+8192*D^2
def traceRate (D : ℝ) := localRate D * (41000*D^2) + 36864*D^2 + 256*D

theorem slope_bound (hw : Budget w D) (hs : s ∈ Set.Icc 0 (t^2)) (hx : x ∈ Set.Icc 0 t)
    {v : Vec (Basis X K)} (hu : mass v = 1)
    (z : ev v (br (flow K w s h x) (rotate K w)) = 0) :
    |ev v (kinetic K w) - 2*x*ev v (bonus K w)| ≤
      localRate D * cost v + 36864*D^2*t^2*size X := by
  simp only [flow,br_subL,br_smulL,global_charge,smul_zero,sub_zero,ev_sub,ev_smul] at z
  have hd := hw.pos
  have ht := hx.1.trans hx.2
  have a := hw.split v
  have k : |x * (ev v (br (kinetic K w) (rotate K w)) - ev v (bonus K w))| ≤
      2048 * D * (t^2 * (D * size X) + 2 * D * cost v) := by
    rw [abs_mul,abs_of_nonneg hx.1]
    refine (mul_le_mul hx.2 (hw.bracket hu) (abs_nonneg _) ht).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hw.2.1.root v t) (by positivity)
  have j : |(s-x^2) * ev v (br (bonus K w) (rotate K w))| ≤
      t^2 * (16384 * D^2 * size X) := by
    rw [abs_mul]
    have r : |s-x^2| ≤ t^2 := abs_le.mpr (by
      constructor <;> linarith [hs.1,hs.2,sq_nonneg x,pow_le_pow_left₀ hx.1 hx.2 2])
    exact mul_le_mul r (hw.remainder hu) (abs_nonneg _) (sq_nonneg t)
  unfold localRate
  rw [abs_le] at a k j ⊢
  constructor <;> linarith only [a.1,a.2,k.1,k.2,j.1,j.2,z]

end Flow
end HH
