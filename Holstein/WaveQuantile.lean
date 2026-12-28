module

public import Holstein.WaveCDF

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

open Function

def inv (f : ℝ → ℝ) := invFun (cumulative f)

variable (p : Density f) {y : ℝ} (hy : y ∈ Set.Ioo 0 (mass f))
include p hy

theorem Density.hit : cumulative f (inv f y) = y := by
  obtain ⟨a,i⟩ := (p.bottom.eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨b,j⟩ := (p.top.eventually (lt_mem_nhds hy.2)).exists
  have g : Continuous (cumulative f) := continuous_iff_continuousAt.mpr fun x => (p.rate x).continuousAt
  have e : a < b := p.inc.lt_iff_lt.mp (i.trans j)
  obtain ⟨x,_,w⟩ := intermediate_value_Icc e.le g.continuousOn (show y ∈ Set.Icc _ _ from ⟨i.le,j.le⟩)
  exact invFun_eq ⟨x,w⟩

theorem Density.slope : HasDerivAt (inv f) (f (inv f y))⁻¹ y := by
  have e : ∀ᶠ z in 𝓝 y, cumulative f (inv f z) = z :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hy)).mono fun _ h => p.hit h
  refine (p.rate (inv f y)).of_local_left_inverse ?_ (p.pos _).ne' e
  refine tendsto_order.mpr ⟨fun i h => ?_,fun i h => ?_⟩
  · have k : cumulative f i < y := (p.inc h).trans_eq (p.hit hy)
    filter_upwards [e,lt_mem_nhds k] with z a b
    exact p.inc.lt_iff_lt.mp (by rwa [a])
  have k : y < cumulative f i := (p.hit hy).symm.trans_lt (p.inc h)
  filter_upwards [e,gt_mem_nhds k] with z a b
  exact p.inc.lt_iff_lt.mp (by rwa [a])

omit hy in
theorem Density.transport (q : Density g) (x : ℝ) :
    let w := mass g / mass f
    HasDerivAt (fun z => inv g (w * cumulative f z))
      ((g (inv g (w * cumulative f x)))⁻¹ * (w * f x)) x := by
  have i := p.inside x
  have r : 0 < mass g / mass f := div_pos q.size p.size
  refine (q.slope ?_).comp x ((p.rate x).const_mul (mass g / mass f))
  exact ⟨mul_pos r i.1,(mul_lt_mul_of_pos_left i.2 r).trans_eq (div_mul_cancel₀ _ p.size.ne')⟩

end Wave
end HH
