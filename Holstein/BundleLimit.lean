module

public import Holstein.BundleCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {A V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m : A → ℕ} {l : Filter A}
    {k : ℕ} {t : A → Fin k → ℝ} {u : A → V → ℂ} {θ : A → V → ℝ} {U : V → ℂ} {φ : V → ℝ}
    (D : Book ρ₀) (a : V → Color) (w : P → ℂ) (F : P → V → Letter)


theorem moving (f : Window l m t) (e : Tendsto u l (𝓝 U)) (o : Tendsto θ l (𝓝 φ)) :
    Tendsto (fun i => Mesh.moment (drift V D (m i)) (interaction (m i) w F)
      (probes (m i) D a (u i) (θ i)) (List.ofFn (t i))) l (𝓝 (pay D a φ w F ^ k)) := by
  simp only [moment,powers]
  exact tendsto_finsetSum _ fun p _ =>
    (joint_limit D a f e o (letters F p)).const_mul _

theorem uniform (p : Tendsto m l atTop) (e : Tendsto u l (𝓝 U)) (o : Tendsto θ l (𝓝 φ)) :
    Mesh.limits l (fun i => drift V D (m i)) (fun i => interaction (m i) w F)
      (fun i => probes (m i) D a (u i) (θ i)) 1 (pay D a φ w F) := by
  intro k δ d ε j
  let S := {t : Fin k → ℝ | Mesh.legal (List.ofFn t) ∧ δ ≤ Mesh.initial (List.ofFn t)}
  let L := l ×ˢ Filter.principal S
  have b : Tendsto (@Prod.fst A (Fin k → ℝ)) L l := tendsto_fst
  have z : Window L (m ∘ Prod.fst) Prod.snd :=
    ⟨p.comp b,δ,d,tendsto_snd.eventually (eventually_mem_set.mpr (mem_principal.mpr Set.Subset.rfl))⟩
  have r := moving D a w F z (e.comp b) (o.comp b)
  obtain ⟨B,y,C,i,h⟩ := Filter.mem_prod_iff.mp (Metric.tendsto_nhds.mp r ε j)
  filter_upwards [y] with n hn q g g' t'
  subst k
  have a : q.get ∈ S := by simpa only [S,Set.mem_ofPred_eq,List.ofFn_get] using And.intro g' t'
  have v := h (a:=(n,q.get)) ⟨hn,mem_principal.mp i a⟩
  simp only [Set.mem_ofPred_eq,Function.comp_apply,dist_eq_norm,List.ofFn_get] at v
  rw [one_mul];exact v.le

theorem thermal (p : Tendsto m l atTop) (e : Tendsto u l (𝓝 U)) (o : Tendsto θ l (𝓝 φ)) :
    Tendsto (fun i => trace (probes (m i) D a (u i) (θ i) * NormedSpace.exp
      (drift V D (m i) + interaction (m i) w F))) l (𝓝 (Complex.exp (pay D a φ w F))) := by
  have b : 1 ≤ ceiling V w (pay D a φ w F) := le_max_left ..
  have c : 0 ≤ toll D a U + 1 := by linarith [toll_nn D a U]
  rw [← one_mul (Complex.exp _)]
  refine Mesh.trace_limit (uniform D a w F p e o) ?_ c b
  filter_upwards [p.eventually (eventually_gt_atTop 0),reserve_cap D a e] with i h v
  let : NeZero (m i) := ⟨h.ne'⟩
  exact guard D a (u i) (θ i) w F v _

end Bundle
end HH
