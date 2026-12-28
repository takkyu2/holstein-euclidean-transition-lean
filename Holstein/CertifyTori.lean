module

public import Holstein.CertifyFlux
public import Holstein.CoveredCorner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Certify

open Word Matrix Heat Flow
open Z8
variable {d m L : ℕ} [NeZero m] [NeZero L] {β t μ : ℝ}

theorem tori : Euclidean.Tori := by
  intro d m L _ _ h
  refine ⟨crystal d m h,wave_test d L,fun _ _ _ b => flux h b,?_⟩
  intro t β b
  obtain ⟨_,g,l,r⟩ := finite_z8 d m h t b
  refine ⟨g,l,fun μ => ?_⟩
  obtain ⟨i,j,p,_⟩ := r μ
  refine ⟨i,j,p,?_,fun x y => ⟨pairing_limit h b x y,staggered_limit h b x y⟩,
    fun c => Osc.motion_limit (budget d m h) c t μ⟩
  obtain ⟨a,C,S,M,f,k,w,z⟩ := pair_census h b t μ d m
  rw [← meanCharge_eq (budget d m h) b f] at f
  exact ⟨C,S,M,f,k,w,z⟩

theorem transition (d : ℕ) (a : 2 ≤ d) (b : d ≤ 3) : Euclidean.Direct d :=
  Z8.direct d a b

end Certify
end HH
