module

public import Holstein.Crossover

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {d m L : ℕ} [NeZero m] [NeZero L] {β t h c : ℝ}

def limitPressure (c h : ℝ) :=
  (Δ - sInf {w | ∃ A B, Cell.Valid A ∧ Cell.Valid B ∧ Cell.freeCell Δ c h A B = w})/2

theorem attained {A B : Cell.Spin} (p : Cell.Minimizes Δ c h A B) :
    limitPressure c h = (Δ-Cell.freeCell Δ c h A B)/2 := by
  have g : IsLeast {w | ∃ X Y, Cell.Valid X ∧ Cell.Valid Y ∧ Cell.freeCell Δ c h X Y = w}
      (Cell.freeCell Δ c h A B) := by
    refine ⟨⟨_,_,p.1,p.2.1,rfl⟩,?_⟩
    rintro _ ⟨X,Y,u,v,rfl⟩
    exact p.2.2 _ _ u v
  rw [limitPressure,g.csInf_eq]

theorem isolated_price (m : ℕ) [NeZero m] (hc : 0 < c)
    {A B : Cell.Spin} (p : Cell.Minimizes Δ c h A B) :
    |Macro.pressure (Fin m) c h / (c * m) - 2*limitPressure c h| ≤ rate (Fin m) c := by
  have l := lower_moving (Fin m) hc h h p.1 p.2.1
  let F := Cell.freeCell Δ c h A B
  have g := (le_add_of_nonneg_right (gibbs_ge (defect_nn p.2.2))).trans
      (estimate_moving (Fin m) hc h h F)
  simp only [sub_self,abs_zero,mul_zero,sub_zero,add_zero,F,size,Fintype.card_fin] at l g
  rw [attained p,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_of_nonneg (sub_nonneg.mpr l)]
  linarith only [g]

theorem has_minimum (hc : 1000000 ≤ c) (p : h ∈ Set.Icc 0 (Δ-1/32)) :
    ∃ A B, Cell.Minimizes Δ c h A B := by
  obtain ⟨R,H,a,_,_,_,_,w,_⟩ := Cell.unit_cell c hc
  have q := (w h p).2.2.2.2.2
  rcases le_total h H with l|l
  · exact ⟨_,_,(q _ _).mpr (.inl ⟨l,.inl ⟨rfl,rfl⟩⟩)⟩
  exact ⟨_,_,(q _ _).mpr (.inr ⟨l,rfl,rfl⟩)⟩

end Z8
end HH
