module

public import Holstein.RelayLens

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m K : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)
variable {A : Type} {l : Filter A} {N : A → ℕ} {t : A → ℝ}
    {u : A → V → ℂ} {b : A → V → ℝ} {U : V → ℂ} {g : E → Arc V}


omit [DecidableEq V] in
theorem moving_ground (m : ℕ) (N : A → ℕ) (e : Tendsto u l (𝓝 U)) (o : Tendsto b l (𝓝 θ)) :
    Tendsto (fun i => (insertAll m (N i) D a (u i) (b i)).submatrix
        (ground (N i)) (ground (N i))) l (𝓝 (rel (sites m V).symm (probes m D a U θ))) := by
  simp only [ground_read]
  refine tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun t => ?_
  have c : Continuous (fun y : (V → ℂ) × (V → ℝ) =>
      rel (sites m V).symm (probes m D a y.1 y.2) s t) := by
    simp only [rel_at,probes,pack_apply,Port.probe,filterOp,Matrix.smul_apply,
      diagonal_mul,Matrix.sum_apply,Port.multiplier,wave]
    fun_prop
  have z : Tendsto (fun i => (u i,b i)) l (𝓝 (U,θ)) := by
    rw [nhds_prod_eq];exact e.prodMk o
  simpa only [Function.comp_def] using (c.tendsto (U,θ)).comp z

theorem moving_insert (m : ℕ) [NeZero m] (N : A → ℕ) (b : A → V → ℝ)
    (e : Tendsto u l (𝓝 U)) :
    ∀ᶠ i in l, OpBound (insertAll m (N i) D a (u i) (b i))
      (∏ v, (guardNorm m D (a v) (U v) + 1)) := by
  filter_upwards [eventually_all.mpr fun v : V =>
    stable_guard D (a v) m (tendsto_pi_nhds.mp e v)] with i z
  exact rel_bound _ (op_pack fun v => z v _ _)

omit [DecidableEq V] in
theorem moving_test (m : ℕ) (p : V → Pick m) (N : A → ℕ) (d : Tendsto t l (𝓝[>] 0))
    (e : Tendsto u l (𝓝 U)) (o : Tendsto b l (𝓝 θ)) :
    Tendsto (fun i => (tested m (N i) D a (u i) (b i) p (t i)).submatrix
        (ground (N i)) (ground (N i))) l (𝓝 (rel (sites m V).symm (probes m D a U θ))) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  let F (v : V) (r : ℝ) :=
    (gate (p v) r ((joinSites V m 0).symm (ground 0 x) v)
      ((joinSites V m 0).symm (ground 0 y) v) : ℂ)
  have k (v : V) : Tendsto (fun i => F v (t i)) l (𝓝 1) := by
    have j := d.mono_right nhdsWithin_le_nhds
    unfold F
    cases p v with
    | none => simp [gate]; exact tendsto_const_nhds
    | some a =>
      simp only [gate]
      split
      · simp; exact tendsto_const_nhds
      · simpa using (tendsto_const_nhds (x:=(1:ℝ))).add j |>.ofReal
  have q : Tendsto (fun i => ∏ v, F v (t i)) l (𝓝 1) := by
    simpa using tendsto_finsetProd (s:=univ) fun v _ => k v
  have h := q.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (moving_ground D a θ m N e o) x) y)
  rw [one_mul] at h
  apply h.congr
  intro i
  simp only [submatrix_apply,tested,insertAll,rel_at,pack_apply,sensor_apply,prod_mul_distrib]
  congr 1

theorem test_bound (m : ℕ) [NeZero m] (p : V → Pick m) (N : A → ℕ) (b : A → V → ℝ)
    (d : Tendsto t l (𝓝[>] 0)) (e : Tendsto u l (𝓝 U)) :
    ∀ᶠ i in l, OpBound (tested m (N i) D a (u i) (b i) p (t i))
      (∏ v, 2 * (guardNorm m D (a v) (U v) + 1)) := by
  filter_upwards [eventually_all.mpr fun v : V =>
    stable_guard D (a v) m (tendsto_pi_nhds.mp e v),d.eventually self_mem_nhdsWithin,
    (d.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one] with i z r s
  exact rel_bound _ (op_pack fun v => sensor_bound (p v) (z v _ _) r s)

abbrev Paths (m : ℕ) (g : E → Arc V) := ∀ i, Route (wire m g i)

def rawTrace (m K : ℕ) (D : Book ρ₀) (g : E → Arc V) (r : Paths m g) (a : V → Color)
    (u : V → ℂ) (θ : V → ℝ) (t : ℝ) (p : V → Pick m) :=
  trace (tested m K D a u θ p t * NormedSpace.exp
    ((-(spinBeta (Fin m) D.c/t^2)) • complexify
      (Transition.ham K (wire m g) r (fieldAt D m) t)))

theorem phonon_limit (m : ℕ) [NeZero m] (s : distinct g) (r : Paths m g)
    (p : V → Pick m) (j : Tendsto N l atTop)
    (d : Tendsto t l (𝓝[>] 0)) (e : Tendsto u l (𝓝 U)) (o : Tendsto b l (𝓝 θ)) :
    Tendsto (fun i => rawTrace m (N i) D g r a (u i) (b i) (t i) p) l
      (𝓝 (spinTrace m D g a U θ)) := by
  rw [← spin_heat]
  have h : 0 < spinBeta (Fin m) D.c := div_pos D.positive (mul_pos (size_pos _) J_pos)
  exact graph_limit r (wire_simple s m) (fieldAt D m) j d h (test_bound D a m p N b d e)
    (moving_test D a θ m p N d e o)

end Relay
end HH
