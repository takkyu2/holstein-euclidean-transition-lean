module

public import Holstein.RandomClocks

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]
variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}
variable {σ : Kinds k}
variable {Z : Ω → Tape k}

variable {X : Type} [Fintype X] [DecidableEq X]

def segment (w : Edge X → ℝ) (t μ : ℝ) (K : ℕ) (r : Visit X) :=
  letter w t μ K (realize t r.leave) * letter w t μ K (realize t r.arrive)

theorem regroup (w : Edge X → ℝ) (t μ : ℝ) (K : ℕ) (z : List (Visit X)) :
    (((visits z).map (realize t)).map (letter w t μ K)).prod =
      (z.map (segment w t μ K)).prod := by
  induction z with
  | nil => simp [visits]
  | cons r z ih =>
    rw [show visits (r::z) = r.leave::r.arrive::visits z by simp [visits,Visit.plans]]
    simp only [List.map_cons,List.prod_cons,ih,segment,Matrix.mul_assoc]

def cutValue (t h β : ℝ) (B : Op (Infinity (Fin m))) (σ : Kinds k)
    (p : Draws m k) (K : ℕ) (z : Tape k) :=
  approximate (fun _ => 1) t (t^2*h)
    ((fullList B (endTime β z) (adjust z) (actual β σ p z)).map (realize t)) K

theorem Random.headerRF (u : Random Z) (t h β : ℝ) (B : Op (Infinity (Fin m))) (K : ℕ) :
    Entries (fun x => letter (fun _ => 1) t (t^2*h) K
      (realize t (header B (endTime β (Z x)) (adjust (Z x))))) := by
  exact entries_event (e:=fun x => realize t (header B (endTime β (Z x)) (adjust (Z x))))
    (s:=false) (((u.finish β).div_const _).sub u.lossSum) (fun _ => rfl)
    (constant (complexify B)) _

theorem Random.cutRF (u : Random Z) (t h β : ℝ) (B : Op (Infinity (Fin m))) (σ : Kinds k)
    (p : Draws m k) (K : ℕ) :
    Measurable (fun x => cutValue t h β B σ p K (Z x)) := by
  simp only [cutValue,approximate,fullList,List.map_cons,List.prod_cons,regroup,actual,List.map_ofFn]
  exact ((u.headerRF t h β B K).mul (entries_prod (fun j x =>
    segment (fun _ => 1) t (t^2*h) K (placeIn β σ p (Z x) j))
    (fun j => (u.leaveRF _ _ _ _ j _ _ _).mul (u.arriveRF _ _ _ _ j _ _ _)))).trace

theorem cut_actual [NeZero m] {t β C : ℝ} {p : Draws m k}
    (h : ℝ) (B : Op (Infinity (Fin m))) (v : 0 < C) (g : ∀ j, Bnd (sectionOp B j) C)
    (o : OpenAt t (endTime β z) (adjust z) (actual β σ p z)) :
    Tendsto (fun K => cutValue t h β B σ p K z) atTop
      (𝓝 (result (fun _ => 1) t h
        (fullList B (endTime β z) (adjust z) (actual β σ p z)))) := by
  let U := C⁻¹ • B
  have l := good_times o U (fun j => qualify_scaled v (g j))
  have r := convergence (complete_budget (Fin m)) t (t^2*h) l (by simp [fullList])
  have e : C • U = B := smul_inv_smul₀ v.ne' B
  have j := (r.const_mul (C:ℂ)).congr (fun K =>
    (smul_cut (fun _ => 1) t (t^2*h) C U K _ _ _).symm)
  rw [e] at j
  exact tendsto_nhds_limUnder ⟨_,j⟩

end T5
end HH
