module

public import Holstein.ArcMask

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def untilt : ℝ → ℝ := Function.invFun tilt
def G (x : ℝ) := rest (untilt x)

theorem rate_pos (x : ℝ) : 0 < rate x := lt_of_lt_of_le (by norm_num) (rate_bound x).1
theorem tilt_inc : StrictMono tilt :=
  strictMono_of_deriv_pos fun x => (tilt_der x).deriv.symm ▸ rate_pos x

theorem tilt_surj : Function.Surjective tilt := by
  intro y
  have g : Continuous tilt := by unfold tilt;fun_prop
  have h (x : ℝ) := abs_le.mp (trig_bound (abs_sin_le_one x))
  obtain ⟨x,_,w⟩ := intermediate_value_Icc (by linarith : y-1 ≤ y+1) g.continuousOn
    (show y ∈ Set.Icc _ _ by
      constructor <;> unfold tilt <;> linarith [(h (y-1)).1,(h (y+1)).2])
  exact ⟨x,w⟩

@[simp] theorem left (x : ℝ) : untilt (tilt x) = x :=
  Function.leftInverse_invFun tilt_inc.injective x
@[simp] theorem right (x : ℝ) : tilt (untilt x) = x :=
  Function.invFun_eq (tilt_surj x)

theorem untilt_der (x : ℝ) : HasDerivAt untilt (rate (untilt x))⁻¹ x := by
  refine (tilt_der _).of_local_left_inverse ?_ (rate_pos _).ne' (Eventually.of_forall right)
  refine tendsto_order.mpr ⟨fun i h => ?_,fun i h => ?_⟩
  · filter_upwards [lt_mem_nhds ((tilt_inc h).trans_eq (right x))] with z a
    exact tilt_inc.lt_iff_lt.mp (by rwa [right])
  filter_upwards [gt_mem_nhds ((right x).symm.trans_lt (tilt_inc h))] with z a
  exact tilt_inc.lt_iff_lt.mp (by rwa [right])

end Arc
end HH
