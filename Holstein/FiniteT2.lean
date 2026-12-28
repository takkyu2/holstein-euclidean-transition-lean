module

public import Holstein.ProjectedWord

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

variable [Nonempty X]

theorem physical_T2 (hw : Budget w D) (u : Frame w t U) (a : allowance X D t μ ≤ 1/48)
    (b : 256 * vol X + 2 ≤ β)
    (R : COp (Basis X K)) (p : UnitBound R) (q : List (Interval (Basis X K)))
    (g : Legal q) (e : lengthSum q = β) :
    ‖value (ham K w t μ) oddSector R q‖ / Z (ham K w t μ) U β ≤
      2 * exp (-bill q/8) := by
  have m : ∀ i j, U i j ≠ 0 → oddSector i = oddSector j :=
    fun i j h => sector_label (u.2 i j h).symm
  rw [present_value (ham_sym ..) (u.eigen μ) m]
  have v := T2 hw u a b (present_unit u.1.1 p) (present_legal u.1.1 g)
    ((times U q).1.trans e)
  rw [(times U q).2] at v
  exact v

omit [DecidableEq X] [Nonempty X] in
theorem trace_schedule (D h : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), allowance X D t (t^2*h) ≤ 1/48 ∧ 256 * vol X + 2 ≤ b/t^2 := by
  have z : Tendsto (fun t => allowance X D t (t^2*h)) (𝓝[>] 0) (𝓝 0) := by
    have i := tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))
    simpa [allowance] using ((i.abs.const_mul (8*D)).add ((i.pow 2).mul_const h).abs).mul_const (vol X)
  exact (z.eventually_le_const (by norm_num : (0:ℝ) < 1/48)).and
    ((cold hb).eventually (eventually_ge_atTop _))

theorem T2_all (hw : Budget w D) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ K, ∀ U : Op (Basis X K), Frame w t U →
      ∀ R : COp (Basis X K), UnitBound R → ∀ q : List (Interval (Basis X K)),
      Legal q → lengthSum q = b/t^2 →
      ‖value (ham K w t (t^2*h)) oddSector R q‖ / Z (ham K w t (t^2*h)) U (b/t^2) ≤
        2 * exp (-bill q/8) := by
  filter_upwards [trace_schedule (X:=X) D h hb] with t ht k V v R p q g e
  exact physical_T2 hw v ht.1 ht.2 R p q g e

end Word
end HH
