module

public import Holstein.RelayTrace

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


theorem compact_eventually {Y A : Type} [TopologicalSpace Y] {S : Set Y} {l : Filter A}
    {p : A → Y → Prop} (h : IsCompact S)
    (k : ∀ y ∈ S, ∀ᶠ z in l ×ˢ 𝓝 y, p z.1 z.2) :
    ∀ᶠ i in l, ∀ y ∈ S, p i y := by
  refine h.induction_on (p:=fun T => ∀ᶠ i in l, ∀ y ∈ T, p i y) ?_ ?_ ?_ ?_
  · simp
  · intro U T e t
    exact t.mono fun i a y u => a y (e u)
  · intro U T u t
    filter_upwards [u,t] with i a b y hy
    exact hy.elim (a y) (b y)
  intro y hy
  obtain ⟨B,m,G,o,t⟩ := Filter.mem_prod_iff.mp (k y hy)
  refine ⟨G,mem_nhdsWithin_of_mem_nhds o,?_⟩
  filter_upwards [m] with i j x a
  exact t (a:=(i,x)) ⟨j,a⟩

instance finite_route {W : Type} [Fintype W] (e : Link W) : Finite (Route e) :=
  Finite.of_injective (fun r => (r.hand,r.tail)) (by
    rintro ⟨h,t,a,b⟩ ⟨h',t',a',b'⟩ f
    simp at f
    obtain ⟨rfl,rfl⟩ := f
    rfl)

def ideal (D : Book ρ₀) (g : E → Arc V) (a : V → Color) (θ : V → ℝ) :=
  ((exp (∑ i, edgePay D a θ (g i)) : ℝ):ℂ)

omit [Fintype V] [DecidableEq V] in
theorem ideal_cont (g : E → Arc V) : Continuous (ideal D g a) := by
  unfold ideal
  refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_finsetSum _ ?_))
  intro i _
  cases e : (g i).direct <;>
    simp only [edgePay,sideEnergy,azimuth,e,Bool.false_eq_true,↓reduceIte] <;> fun_prop

abbrev Params (V : Type) := (V → ℂ) × (V → ℝ)

theorem spin_cont (g : E → Arc V) (m : ℕ) :
    Continuous (fun z : Params V => spinTrace m D g a z.1 z.2) := by
  unfold spinTrace
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [diag_apply,Matrix.mul_apply,probes,pack_apply,Port.probe,
    filterOp,Matrix.smul_apply,Matrix.sum_apply,Port.multiplier,wave]
  fun_prop

end Relay
end HH
