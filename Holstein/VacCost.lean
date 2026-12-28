module

public import Holstein.VacLocal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Vacancy

open Heat Flow Matrix Word Kubo
variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {x : Site X} {e : Edge X} {b : Bool}

def fee (x y : Site X) : ℝ := if x = y then 32 else 0

theorem edge (x : Site X) (e : Edge X) (K : ℕ) :
    Bnd (br (JW e (hop K)) (loc x (switch true K))) (fee x (left e) + fee x (right e)) := by
  by_cases o : Off x e
  · rw [remote o,fee,fee,ite_eq_right o.1,ite_eq_right o.2,add_zero]
    exact Bnd.zero
  refine (comm_bound ((hop_bound K).JW' e) ((small true K).loc' x)).mono ?_
  unfold Off at o
  unfold fee
  split_ifs <;> norm_num
  tauto

theorem kinetic_site (h : Rows w D) (x : Site X) (K : ℕ) :
    Bnd (br (kinetic K w) (loc x (switch true K))) (D*32) := by
  simp only [kinetic,br_sumL,br_smulL]
  refine (Bnd.sum (s:=univ) (fun e _ => (edge x e K).smul (w e))).mono ?_
  simp only [abs_of_nonneg (h.1 _)]
  refine (h.ends (fee x) (by intro i;unfold fee;split <;> norm_num)).trans_eq ?_
  simp [fee]

def price (D t μ : ℝ) := |t| * (D*32) + |μ| * 2

theorem price_nn (h : 0 ≤ D) (t μ : ℝ) : 0 ≤ price D t μ := by
  unfold price;positivity

theorem cost (h : Rows w D) (x : Site X) (K : ℕ) (t μ : ℝ) :
    Bnd (br (ham K w t μ) (loc x (switch true K))) (price D t μ) := by
  rw [ham,br_subL,br_subL,br_smulL,br_smulL,(comm_site x K).1,(comm_site x K).2]
  refine ((Bnd.zero.sub ((kinetic_site h x K).smul t)).sub
    ((((small true K).loc' x).smul (-2:ℝ)).smul μ)).mono ?_
  simp [price]

end Vacancy
end HH
