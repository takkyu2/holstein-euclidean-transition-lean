module

public import Holstein.CertifyTori

@[expose] public section
noncomputable section

namespace HH

/-- On the periodic decorated tori at U = g = ω = 1, fix one cell size,
positive hopping, and temperature before varying the chemical potential.
The same pressure corner separates the full intervals in Direct. -/
theorem euclidean_transition :
    Microscopic ∧ LatticeCAR ∧ Variational ∧ WaveOrder ∧ FarOrder ∧
    Heat.ThermalValidity ∧ Heat.FiniteThermodynamics ∧ Spectrum.CompleteGibbs ∧
    Euclidean.Operators ∧ Euclidean.Tori ∧ ∀ d, 2 ≤ d → d ≤ 3 → Euclidean.Direct d := by
  exact ⟨microscopic_proof,lattice_proof,variational_proof,wave_order,far_order,
    Heat.thermal_validity,Heat.finite_thermodynamics,Spectrum.complete_gibbs,
    Certify.operators,Certify.tori,Certify.transition⟩

end HH
