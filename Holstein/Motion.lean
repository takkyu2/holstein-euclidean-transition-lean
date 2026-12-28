module

public import Holstein.ReflectCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

open Phase
variable {V T : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype T] [Nonempty T]
variable {F : ℝ → Model V (Color × T)} {B δ ε x y : ℝ}

def rangeField (B : ℝ) := 100 * (1+B)
def zone (B : ℝ) := Set.Icc (-(rangeField B)) (rangeField B)
def middle (B : ℝ) := Set.Icc (-(rangeField B/2)) (rangeField B/2)

instance : Nonempty Color := ⟨.sc⟩

structure Motion (F : ℝ → Model V (Color × T)) (B δ ε : ℝ) : Prop where
  base : (F 0).LocalBound B
  degree : (F 0).dirs.card ≤ 3
  label : ∀ u, (F u).col = Prod.fst
  bias : ∀ u ∈ zone B, ∀ v ∈ zone B, (F u).Across (F v) (u-v) ε
  flip : ∀ u ∈ zone B, ∃ r, (F u).Reflects r
  small : ε+δ ≤ 1/4
  nn : 0 ≤ δ

namespace Motion
variable (h : Motion F B δ ε)
include h

omit [Fintype T] [Nonempty T] in
theorem reach : 0 < rangeField B := by unfold rangeField;linarith [h.base.nn]

omit [Fintype T] [Nonempty T] in
theorem core : middle B ⊆ zone B := by
  exact Set.Icc_subset_Icc (by linarith [h.reach]) (by linarith [h.reach])

theorem opt (x : ℝ) (a : Color) : ∃ p, (F x).Maximizer a δ p :=
  (F x).maximizer ⟨(a,Classical.arbitrary _),by rw [h.label]⟩ h.nn

theorem symmetric (z : x ∈ zone B) : (F x).price .cm δ = (F x).price .cp δ := by
  obtain ⟨r,w⟩ := h.flip x z
  exact (F x).reflected w (h.opt x .cp).choose_spec (h.opt x .cm).choose_spec

theorem change (a : Color) (u : x ∈ zone B) (v : y ∈ zone B) :
    |(F x).price a δ - (F y).price a δ - (x-y)*signal a| ≤ (ε+δ)*|x-y| :=
  (h.bias _ u _ v).estimate _ (h.opt x a).choose_spec (h.opt y a).choose_spec

theorem continuous (a : Color) : ContinuousOn (fun x => (F x).price a δ) (zone B) := by
  apply (LipschitzOnWith.of_dist_le_mul (K:=2) ?_).continuousOn
  intro u hu v hv
  simp only [Real.dist_eq,NNReal.coe_ofNat]
  exact ((h.bias _ hu _ hv).lip _ (h.opt u a).choose_spec (h.opt v a).choose_spec).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.small]) (abs_nonneg _))

theorem center_range (a : Color) :
    (F 0).price a δ ∈ Set.Icc (log (size T)-4*B) (log (size T)+4*B+2) := by
  have l := (h.opt 0 a).choose_spec
  refine ⟨(F 0).lower_bound h.base h.degree h.nn (Prod.mk a) (fun _ _ e => (Prod.mk.inj e).2)
    (fun _ => by rw [h.label]) l,?_⟩
  refine ((F 0).true_price l).trans (((F 0).free_bound h.base h.degree).trans ?_)
  have b : size (Color × T) = 3*size T := by
    simp [size,Fintype.card_prod,show Fintype.card Color = 3 by decide]
  rw [b,log_mul (by norm_num) (size_pos T).ne']
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

end Motion

end Model

end Wall
end HH
