module

public import Holstein.BandRoot

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {A Y : Type} {I : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [Fintype Y] [DecidableEq Y] {l : Filter A}
    {L : ∀ a, Layer (I a) Y} {t : A → ℝ} {D b M : ℝ} {H : Op Y}

variable [Nonempty Y] (p : ∀ a, Gap (L a) D) (u : Tendsto t l (𝓝[>] 0)) (q : 0 < b)
    (w : ∀ a, ∑ i, exp (-(L a).E i) ≤ M) (e : Tendsto (fun a => effective (L a)) l (𝓝 H))
    (h : Hᵀ = H)
include p u q w e h

theorem band_limit :
    Close l (fun a => embedC (L a).e (complexify (kernel H b)))
      (fun a => complexify (kernel (hamAt (L a) (t a)) (b/(t a)^2))) := by
  let U := fun a => pad (L a).e (squareRoot H b)
  let R := fun a => rootT (L a) b (t a)
  have x : Tendsto (fun a => ∑ i, mass (U a i)) l (𝓝 (sumZ H b)) :=
    tendsto_const_nhds.congr fun a => by simp only [U,pad_mass (L a).e.injective,mass_root h]
  have y : Tendsto (fun a => ∑ i, mass (R a i)) l (𝓝 (sumZ H b)) :=
    (partition_limit p u q w e h).congr fun a => (mass_root (hamAt_T (p a) _) _).symm
  refine (close_hs x y (discrepancy_limit p u q w e h)).rewrite (fun a => ?_) (fun a => ?_)
  · rw [embedC_padding (L a).e.injective]
    simp only [U,← pad_mul (L a).e.injective,squared h]
  · exact congrArg complexify (squared (hamAt_T (p a) _) _)

omit p u q w e h [Nonempty Y] [DecidableEq Y] in
theorem trace_subspace {J : Type} [Fintype J] [DecidableEq J] (e : Y → J)
    (B : COp Y) (F : COp J) :
    trace (F * embedC e B) = trace (F.submatrix e e * B) := by
  rw [embedC,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,inc_compress]

omit p u q w e h in
theorem close_to {X : Type} [PseudoMetricSpace X] {f g : A → X} {x : X}
    (v : Tendsto f l (𝓝 x)) (k : Tendsto (fun a => dist (f a) (g a)) l (𝓝 0)) :
    Tendsto g l (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε j => ?_
  filter_upwards [Metric.tendsto_nhds.mp v _ (half_pos j),k.eventually_lt_const (half_pos j)]
    with a p q
  rw [dist_comm] at q
  exact (dist_triangle (g a) (f a) x).trans_lt (by linarith only [p,q])

/-- The low sector has fixed dimension. Excited spaces and insertions
can vary along the filter, with no symmetry required of the insertion. -/
theorem thermal_limit [∀ a, Nonempty (I a)] {F : ∀ a, COp (I a)} {G : COp Y} {R : ℝ}
    (f : ∀ᶠ a in l, OpBound (F a) R)
    (g : Tendsto (fun a => (F a).submatrix (L a).e (L a).e) l (𝓝 G)) :
    Tendsto (fun a => trace (F a * NormedSpace.exp
      ((-(b/t a^2)) • complexify (hamAt (L a) (t a))))) l
      (𝓝 (trace (G * NormedSpace.exp ((-b) • complexify H)))) := by
  have c : Close l F F := ⟨R,fun _ => 0,tendsto_const_nhds,f.mono fun _ x => Near.refl x⟩
  have z := (c.mul (band_limit p u q w e h)).tends
  have d : Continuous (fun A : COp Y => trace (A * complexify (kernel H b))) := by
    simp only [trace,diag_apply]
    fun_prop
  have r := ((d.tendsto _).comp g)
  simp_rw [Product.spectral_heat (hamAt_T (p _) _),Product.spectral_heat h]
  simp_rw [trace_subspace] at z
  exact close_to r z

end Schur
end HH
