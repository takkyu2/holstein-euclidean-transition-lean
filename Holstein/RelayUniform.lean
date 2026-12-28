module

public import Holstein.RelayCompact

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


variable {g : E → Arc V} {S : Set (Params V)} {ε : ℝ}

theorem spin_close (g : E → Arc V) (k : IsCompact S) (v : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a : V → Color, ∀ y ∈ S,
      ‖spinTrace m D g a y.1 y.2 - ideal D g a y.2‖ < ε := by
  refine eventually_all.mpr fun a => compact_eventually k fun y _ => ?_
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 y
  have f : Tendsto (@Prod.fst ℕ (Params V)) l atTop := tendsto_fst
  have b : Tendsto (@Prod.snd ℕ (Params V)) l (𝓝 y) := tendsto_snd
  have p := spin_limit D a y.2 g f (continuous_fst.tendsto y |>.comp b) (continuous_snd.tendsto y |>.comp b)
  have t := (ideal_cont D a g).tendsto y.2
  have e := (p.sub (t.comp (continuous_snd.tendsto y |>.comp b))).norm
  change Tendsto _ _ (𝓝 ‖ideal D g a y.2 - ideal D g a y.2‖) at e
  rw [sub_self,norm_zero] at e
  exact e.eventually_lt_const v

theorem raw_close (m : ℕ) [NeZero m] (s : distinct g) (k : IsCompact S) (v : 0 < ε) :
    ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℕ), ∀ r : Paths m g, ∀ a : V → Color,
      ∀ w : V → Pick m, ∀ y ∈ S,
      ‖rawTrace m p.2 D g r a y.1 y.2 p.1 w - spinTrace m D g a y.1 y.2‖ < ε := by
  refine eventually_all.mpr fun r => eventually_all.mpr fun a => eventually_all.mpr fun w =>
    compact_eventually k fun y _ => ?_
  let l := ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℕ)) ×ˢ 𝓝 y
  have f : Tendsto (@Prod.fst (ℝ × ℕ) (Params V)) l (𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℕ)) :=
    tendsto_fst
  have b : Tendsto (@Prod.snd (ℝ × ℕ) (Params V)) l (𝓝 y) := tendsto_snd
  have p := phonon_limit D a y.2 m s r w (tendsto_snd.comp f) (tendsto_fst.comp f) (continuous_fst.tendsto y |>.comp b) (continuous_snd.tendsto y |>.comp b)
  have e := (p.sub (((spin_cont D a g m).tendsto y).comp b)).norm
  rw [sub_self,norm_zero] at e
  exact e.eventually_lt_const v

end Relay
end HH
