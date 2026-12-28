module

public import Holstein.DirectThree
public import Holstein.DirectTwo
public import Holstein.PairCeiling
public import Holstein.PairVolume
public import Holstein.PlaneScaling
public import Holstein.VacDoped
public import Holstein.DensityPin
public import Holstein.PolarRates
public import Holstein.CellSelection

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard
open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z : ℝ} {D : Junction}

def Checkerboard (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  LeftOrder d m c t k ∧ Still d m c t k ∧ Lens.Tracked d m false c t k ∧
    PolarBound d m c t k ∧ LowWaves d m c t k ∧ BoundedPair d m t (beta c m t) (field m t k)

def Coherent (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ShortCharge d m c t k ∧ Keel.Flowing d m c t k ∧ Lens.Tracked d m true c t k ∧
  HighWaves d m c t k ∧
  (d = 3 → Keel.LongPair m c t k ∧ Extensive m c t k ∧
    Lens.Floor 3 m c t k (fun _ => Keel.pairFloor/2) ∧
    RisingPair 3 m t (beta c m t) (field m t k) ∧ BulkStatic m t (beta c m t) (field m t k)) ∧
  (d = 2 → PowerLaw m t (beta c m t) (field m t k) ∧ Census m t (beta c m t) (field m t k) ∧
    RisingPair 2 m t (beta c m t) (field m t k) ∧ Lens.Floor 2 m c t k (fun r => baseline/2 * Drum.depth r))

def Separating (P Q : ℝ → Prop) (h : ℝ) :=
  (∀ k, ¬(P k ∧ Q k)) ∧ ∀ j ∈ Set.Icc 0 (Δ-1/32),
    ((∀ k ∈ Set.Ico 0 j, P k) ∧ (∀ k ∈ Set.Ioc j (Δ-1/32), Q k)) ↔ j = h

def UniqueBoundary (d m : ℕ) [NeZero m] (c t h : ℝ) :=
  let χ := fun k n => Kubo.susceptibility (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k)
  Separating (Checkerboard d m c t) (Coherent d m c t) h ∧
    Separating (fun k => ∃ B, ∀ᶠ n in atTop, χ k n ≤ B) (fun k => Tendsto (χ k) atTop atTop) h

def Direct (d : ℕ) :=
  Tendsto jumpError atTop (𝓝 0) ∧
  ∀ᶠ c : ℝ in atTop, ∃ H z v, Selected c H z v ∧
    H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
    H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
    v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
        Pinned d m c t h z v ∧ Vacancy.Doped d m c t h ∧
        (∀ k ∈ Set.Ico 0 h, Checkerboard d m c t k) ∧
        (∀ k ∈ Set.Ioc h (Δ-1/32), Coherent d m c t k) ∧
        (∀ μ, TraceControl d m t (beta c m t) μ) ∧
        UniqueBoundary d m c t h ∧ (d = 2 → UniformPlane m t (beta c m t))

theorem Wide.coherent (p : Wide d m t D u) (f : Keel.Frost D.c)
    (s : Atlas.Sharp D m t) (w : Drum.winter D.c)
    (l : k ∈ Atlas.area) (h : tuned D m u < k) : Coherent d m D.c t k := by
  have a := Keel.high p f s l h
  have b := Lens.right p l h
  refine ⟨p.high_order l h,a.flowing D rfl,b,high_waves a.stiff,?_,?_⟩
  · rintro rfl
    exact ⟨a.long_pair,extensive p.cold a.long_pair,Lens.three p.cold b a.long_pair,
      rising_three p.two a.long_pair,bulk_static p.two a.long_pair⟩
  rintro rfl
  have r := Drum.lower_pair p f s w l h
  have q := power_law r p.hop p.cold
  have o := census r p.cold
  exact ⟨q,o,rising_plane p.two o,Lens.two p.cold b q⟩

end Z8
end HH
