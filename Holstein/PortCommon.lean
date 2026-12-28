module

public import Holstein.PortAverage

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {A : Type} {l : Filter A} {m : A → ℕ} {k : ℕ} {v : Fin k → Letter}
    {t : A → Fin k → ℝ} {u : A → ℂ} {θ : A → ℝ} {U : ℂ} {φ : ℝ}


def separate {m : ℕ} (f : (Fin k → Fin m) → ℂ) :=
  if j : k ≤ m then f (Fin.castLE j) else 0

theorem same_limit {f : ∀ i, (Fin k → Fin (m i)) → ℂ} {C : ℝ} (p : Tendsto m l atTop)
    (u : ∀ i, Mark.Symmetric (f i)) (d : ∀ᶠ i in l, ∀ y, ‖f i y‖ ≤ C) :
    Tendsto (fun i => dist (separate (f i)) (univ.expect (f i))) l (𝓝 0) := by
  have b : Tendsto (fun n : ℕ => (2:ℝ)*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have z := (tendsto_const_nhds (x:= (k:ℝ) * ((k-1:ℕ):ℝ))).div_atTop b
  have t : Tendsto (fun i => 2*C*Mark.collision k (m i)) l (𝓝 0) := by
    simpa only [Mark.collision,mul_zero,Function.comp_def] using (z.const_mul (2*C)).comp p
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ t
  filter_upwards [p.eventually (eventually_ge_atTop k),p.eventually (eventually_gt_atTop 0),d]
    with i j r e
  let : NeZero (m i) := ⟨r.ne'⟩
  rw [dist_eq_norm,separate,dite_eq_left j]
  simpa only [Fintype.card_fin] using
    Mark.distinct_bias (u i) e (Fin.castLE j) (Fin.castLE_injective j)

theorem shared {V : Type} [Fintype V] {f : ∀ i, V → (Fin k → Fin (m i)) → ℂ}
    {C : V → ℝ} {y : V → ℂ} (p : Tendsto m l atTop)
    (u : ∀ i v, Mark.Symmetric (f i v)) (d : ∀ v, ∀ᶠ i in l, ∀ x, ‖f i v x‖ ≤ C v)
    (a : ∀ v, Tendsto (fun i => univ.expect (f i v)) l (𝓝 (y v))) :
    Tendsto (fun i => univ.expect (fun x => ∏ v, f i v x)) l (𝓝 (∏ v, y v)) := by
  have z (v : V) : Tendsto (fun i => separate (f i v)) l (𝓝 (y v)) := by
    refine Schur.close_to (a v) ?_
    simp only [dist_comm (univ.expect _)]
    exact same_limit p (fun i => u i v) (d v)
  have j : Tendsto (fun i => separate (fun x => ∏ v, f i v x)) l (𝓝 (∏ v, y v)) := by
    refine (tendsto_finsetProd _ (fun v _ => z v)).congr' ?_
    filter_upwards [p.eventually (eventually_ge_atTop k)] with i e
    simp only [separate,dite_eq_left e]
  refine Schur.close_to j (same_limit (C:=∏ v, C v) p ?_ ?_)
  · intro i e x
    exact prod_congr rfl fun v _ => u i v e x
  · filter_upwards [eventually_all.mpr d] with i b x
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => b v x)

end Port
end HH
