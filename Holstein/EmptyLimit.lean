module

public import Holstein.EmptyParity

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {X : Type} [Fintype X] [DecidableEq X]

variable {t h b C : ℝ} {B : Op (Infinity X)}

variable [Nonempty X]

theorem odd_bound (h : ℝ) (hb : 0 < b) (g : 0 < C) (a : ∀ k, Bnd (sectionOp B k) C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖normalized t h b true B‖ ≤ C * (2*exp (-(b/t^2)/8)) := by
  filter_upwards [full_T2 (complete_budget X) h hb,(cold hb).eventually (eventually_ge_atTop 1)]
    with t d v
  have p : 0 < b/t^2 := zero_lt_one.trans_le v
  let U := C⁻¹ • B
  have j := sector_ok (B:=U) p (fun i => qualify_scaled g (a i)) true
  have q := (d _ j (by simp [lengthSum,sector])).2
  simp only [Word.bill,paid,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    sector,↓reduceIte,add_zero] at q
  rw [normalized,(sector_limit p h g a true).2,mul_div_assoc,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos g,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (partition_pos (complete_budget X) _ _ v)]
  exact mul_le_mul_of_nonneg_left q g.le

theorem empty_odd (h : ℝ) (hb : 0 < b) (g : 0 < C) (a : ∀ k, Bnd (sectionOp B k) C) :
    Tendsto (fun t => normalized t h b true B) (𝓝[>] 0) (𝓝 0) := by
  have v : Tendsto (fun t : ℝ => exp (-(b/t^2)/8)) (𝓝[>] 0) (𝓝 0) := by
    simp only [neg_div,Real.exp_neg]
    exact (Real.tendsto_exp_atTop.comp ((cold hb).atTop_div_const
      (by norm_num : (0:ℝ) < 8))).inv_tendsto_atTop
  have d := (v.const_mul 2).const_mul C
  rw [mul_zero,mul_zero] at d
  exact squeeze_zero_norm' (odd_bound h hb g a) d

theorem empty_even (h : ℝ) (hb : 0 < b) (g : 0 < C) (a : ∀ k, Bnd (sectionOp B k) C) :
    Tendsto (fun t => normalized t h b false B) (𝓝[>] 0)
      (𝓝 (normObservable h b (source B) [])) := by
  have u := (bounded_source (complete_budget X) h B g a (z:=[]) (by simp)
    hb (show (0:ℝ) ≤ 0 from le_rfl) hb).2
  have i : durationSpin b ([] : List (Visit X)) = b := by simp [durationSpin]
  rw [normObservable,i,Complex.ofReal_div,completeCell]
  refine u.congr fun t => ?_
  have d : (header B b 0 :: visits []).map (realize t) = [sector B (b/t^2) false] := by
    simp [visits,header,realize,sector,Gap.time]
  rw [result,d];rfl

theorem empty_limit (h : ℝ) (hb : 0 < b) (g : 0 < C) (a : ∀ k, Bnd (sectionOp B k) C) :
    Tendsto (fun t => combined t h b B) (𝓝[>] 0)
      (𝓝 (normObservable h b (source B) [])) := by
  simpa only [combined,add_zero] using (empty_even h hb g a).add (empty_odd h hb g a)

end T5
end HH
