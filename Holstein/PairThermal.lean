module

public import Holstein.PlaneRatio

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {w : Edge X → ℝ}
    {D ρ C S t β μ : ℝ}

theorem weight_nonneg (g : Gibbs w t β μ ρ C S) : 0 ≤ S := by
  refine ge_of_tendsto (Kubo.square_limit g) (Eventually.of_forall fun K => ?_)
  have a := ham_sym K w t μ
  have u := complete a
  rw [Kubo.squareAt,Osc.gibbs a u]
  exact (av_const _ _ _ _).symm.trans_le (av_le _ _ _ fun i => mass_nonneg _)

theorem chi_nonneg (z : Budget w D) (b : 1 ≤ β) (t μ : ℝ) :
    0 ≤ Kubo.susceptibility w t β μ := by
  apply mul_nonneg (mul_nonneg (zero_le_one.trans b) (vol_pos X).le)
  apply setIntegral_nonneg measurableSet_Ioo
  intro s h
  refine ge_of_tendsto (Kubo.interior z b t μ h) (Eventually.of_forall fun K => ?_)
  have a := ham_sym K w t μ
  rw [Kubo.strip,Kubo.band_panel a (complete a)]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (div_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (Z_pos ..).le) (sq_nonneg _)

def pairWeight (d m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ) :=
  vol (Index d m L) * (avg fun x : Box d L => avg fun y : Box d L => pairing m t β μ x y)

def TraceControl (d m : ℕ) [NeZero m] (t β μ : ℝ) :=
  ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → let w := wire d m L
    let S := pairWeight d m L t β μ
    let A := Kubo.toll (m + 2*(d:ℝ)) t μ β
    (∀ K : ℕ, trace (kernel (ham K w t μ) β * annihilate (Index d m L) K) = 0) ∧
    (∀ s ∈ Set.Ioo (0:ℝ) 1, Tendsto (fun K => Kubo.strip w t β μ K s)
      atTop (𝓝 (Kubo.physical w t β μ s)) ∧ |vol (Index d m L) * Kubo.physical w t β μ s - S| ≤ A) ∧
    IntegrableOn (Kubo.physical w t β μ) (Set.Ioo 0 1) ∧
    Tendsto (Kubo.cut w t β μ) atTop (𝓝 (Kubo.susceptibility w t β μ)) ∧
    0 ≤ S ∧ 0 ≤ Kubo.susceptibility w t β μ ∧ Kubo.susceptibility w t β μ ≤ β * (S+2) ∧
    |Kubo.susceptibility w t β μ - β * S| ≤ β * A

theorem trace_control (d m : ℕ) [NeZero m] (t μ : ℝ) (b : 2 ≤ β) :
    TraceControl d m t β μ := by
  intro L _ h
  have i : 1 ≤ β := by linarith only [b]
  have z := budget d m h
  obtain ⟨ρ,C,S,M,g,_,_,e⟩ := pair_census h i t μ d m
  dsimp only [pairWeight]
  rw [← e]
  exact ⟨Kubo.uncharged _ _ _ _,fun _ f => ⟨Kubo.interior z i t μ f,Kubo.uniform z b g f⟩,
    Kubo.integrable z i t μ,Kubo.remove z i t μ,mul_nonneg (vol_pos _).le (weight_nonneg g),
    chi_nonneg z i t μ,Kubo.static_upper z b g,Kubo.both_static z b g⟩

end Z8
end HH
