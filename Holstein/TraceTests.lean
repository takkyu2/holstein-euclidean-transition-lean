module

public import Holstein.Overlap

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {I : Type} [Fintype I] [DecidableEq I]
    {M F U V : Op I} {β : ℝ}

theorem sector_independence (a : Mᵀ = M) (u : Resolves M U) (v : Resolves M V)
    (f : Bnd F 1) (β : ℝ) :
    (∑ i, weight M U β i * ev (U i) F) = ∑ i, weight M V β i * ev (V i) F := by
  have s (x : Vec I) : spread id x = x := funext fun i => spread_on Function.injective_id x i
  have r := heat_compare Function.injective_id (A:=M) (fun _ _ => rfl) u.1 v a β f
  rw [Z_eq a v u,sub_self,sqrt_zero,zero_mul] at r
  simp only [s] at r
  exact sub_eq_zero.mp (abs_nonpos_iff.mp r)

omit [DecidableEq I] in
theorem normalize_trace [Nonempty I] (M U : Op I) (β : ℝ) (g : I → ℝ) :
    average M U β g * Z M U β = ∑ i, weight M U β i * g i := by
  simp only [average,Heat.prob,div_mul_eq_mul_div,← Finset.sum_div,div_mul_cancel₀ _ (Z_pos ..).ne']

omit [DecidableEq I] in
theorem test_avg [Nonempty I] (M U : Op I) (β : ℝ) (g : I → ℝ) (h : ∀ i, |g i| ≤ 1) :
    |average M U β g| ≤ 1 := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (prob_sum M U β).le)
  exact sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_pos (prob_pos ..)]
    exact mul_le_of_le_one_right (prob_pos ..).le (h i)

theorem normalize_cost {a b z y c : ℝ} (hb : |b| ≤ 1)
    (hz : 0 < z) (h : |b*y-a*z| ≤ c) : |a-b| ≤ (c+|y-z|)/z := by
  rw [le_div_iff₀ hz,← abs_of_pos hz,← abs_mul,abs_of_pos hz,
    show (a-b)*z = -(b*y-a*z)+b*(y-z) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rwa [abs_neg]
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

variable {b : ℝ}

def testCost (w : Edge X → ℝ) (h b : ℝ) (p : ℝ × ℕ) :=
  let z := Z (spin w h) (frame (spin w h)) b
  let m := jointZ w h b p
  (√(distance w h b p)*(√z+√m)+|z-m|)/m

theorem cost_limit (hw : Budget w D) (h : ℝ) (hb : 0 < b) :
    Tendsto (testCost w h b) joint (𝓝 0) := by
  let z := Z (spin w h) (frame (spin w h)) b
  have m := Z_limit hw h hb
  have q := (((root_convergence hw h hb).sqrt.mul (m.sqrt.const_add (√z))).add
    (m.const_sub z).abs).div m (Z_pos ..).ne'
  unfold testCost
  simpa only [Pi.div_def,z,sqrt_zero,zero_mul,sub_self,abs_zero,zero_add,zero_div] using q

theorem dual_bound (w : Edge X → ℝ) (h b : ℝ) (p : ℝ × ℕ)
    {V : Op (Basis X p.2)} (v : Resolves (microMat w h p) V)
    {F : Op (Basis X p.2)} (f : Bnd F 1) :
    |average (microMat w h p) V (b/p.1^2) (fun i => ev (V i) F) -
      average (spin w h) (frame (spin w h)) b
        (fun i => ev (low p.2 (frame (spin w h) i)) F)| ≤ testCost w h b p := by
  have a := (complete (spin_sym w h)).1
  have r := complete (micro_sym w h p)
  have g := row_bound f (root0 w h b p.2) (expRoot w h b p)
  unfold root0 expRoot at g
  rw [pad_ev (atoms _),root_trace a,root_trace r.1,pad_mass (atoms _),root_mass a,
    root_mass r.1] at g
  unfold testCost
  dsimp only
  refine normalize_cost ?_ (Z_pos ..) ?_
  · apply test_avg
    intro i
    simpa only [one_mul,low_norm,a.mass_eq] using (f.expect (low p.2 (frame (spin w h) i)))
  · have e := normalize_trace (microMat w h p) V (b/p.1^2) (fun i => ev (V i) F)
    rw [Z_eq (micro_sym w h p) v r,sector_independence (micro_sym w h p) v r f] at e
    rw [normalize_trace,jointZ,e]
    simp_rw [low,spread_ev (atoms _) (A:=F.submatrix (atomGround _) (atomGround _))
      (fun _ _ => rfl)]
    exact g

theorem trace_convergence (hw : Budget w D) (h : ℝ) (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in joint, ∀ V : Op (Basis X p.2), Resolves (microMat w h p) V →
      ∀ F : Op (Basis X p.2), Bnd F 1 →
        |average (microMat w h p) V (b/p.1^2) (fun i => ev (V i) F) -
          average (spin w h) (frame (spin w h)) b
            (fun i => ev (low p.2 (frame (spin w h) i)) F)| < ε := by
  filter_upwards [(cost_limit hw h hb).eventually_lt_const he] with p hp V v F f
  exact (dual_bound w h b p v f).trans_lt hp

end Flow
end HH
