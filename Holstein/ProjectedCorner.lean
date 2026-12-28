module

public import Holstein.LimitPressure

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {c H x y r B δ : ℝ} {s : Cell.Spin} {f : ℕ → ℝ}

theorem match_poles (e : Meeting c H x y s) {a : ℝ × ℝ} {p : Cell.Spin}
    (u : 1/3 < p.2) {h₀ : ℝ}
    (g : ∀ A B, Cell.Minimizes Δ c H A B ↔
       (H ≤ h₀ ∧ Cell.Axial a A B) ∨ (h₀ ≤ H ∧ A = p ∧ B = p)) :
    h₀ = H ∧ zc x y = zc a.1 a.2 ∧ s = p := by
  have h := (g _ _).mp ((e.colors _ _).mpr (Or.inl (show
    (Cell.pole x,Cell.pole y) = poleP x y from rfl)))
  have k := (g _ _).mp ((e.colors _ _).mpr (Or.inr (Or.inr (show (s,s) = plane s from rfl))))
  have i : ¬ Cell.Axial a s s := by
    rintro (⟨w,_⟩|⟨w,_⟩) <;>
      have vh := e.r_bound <;> rw [w,Cell.pole] at vh <;> norm_num at vh
  have j : Cell.pole x ≠ p := by intro z; rw [← z,Cell.pole] at u;norm_num at u
  obtain ⟨l,w⟩ := h.resolve_right fun z => j z.2.1
  obtain ⟨v,t,_⟩ := k.resolve_left fun z => i z.2
  refine ⟨le_antisymm v l,?_,t⟩
  rcases w with ⟨w,z⟩|⟨w,z⟩ <;> simp only [Cell.pole,Prod.mk.injEq] at w z <;>
    unfold zc <;> rw [w.1,z.1]
  ring

theorem corner (hc : 1000000 ≤ c) (e : Meeting c H x y s) :
    HasDerivWithinAt (limitPressure c) (zc x y) (Set.Iio H) H ∧
    HasDerivWithinAt (limitPressure c) s.1 (Set.Ioi H) H := by
  obtain ⟨R,h₀,p,_,_,_,_,w,_,l,v,_⟩ := Cell.unit_cell c hc
  have z := w H (Set.Ioo_subset_Icc_self e.field)
  obtain ⟨rfl',a,b⟩ := match_poles e z.2.2.2.2.1 z.2.2.2.2.2
  subst h₀
  have lc (h : ℝ) (hh : 0 ≤ h) (u : h ≤ H) :
      limitPressure c h = (Δ - Cell.costC Δ c p h)/2 := by
    exact attained ((w h ⟨hh,u.trans e.field.2.le⟩).2.2.2.2.2 _ _ |>.mpr
      (Or.inl ⟨u,Or.inl ⟨rfl,rfl⟩⟩))
  have sc (h : ℝ) (hh : H ≤ h) (u : h ≤ Δ-1/32) :
      limitPressure c h = (Δ - Cell.costS Δ c R h)/2 := by
    exact attained ((w h ⟨e.field.1.le.trans hh,u⟩).2.2.2.2.2 _ _ |>.mpr
      (Or.inr ⟨hh,rfl,rfl⟩))
  have dl := (l.const_sub Δ).div_const 2
  have dr := (v.const_sub Δ).div_const 2
  rw [show -(-2*(((p H).1+(p H).2)/2))/2 = zc x y by rw [a];unfold zc;ring] at dl
  rw [show -(-2*(H/(exp 2+1)))/2 = s.1 by rw [b];unfold Cell.latitude;change _ = H/(exp 2+1);ring] at dr
  refine ⟨dl.hasDerivWithinAt.congr_of_eventuallyEq ?_ (lc _ e.field.1.le le_rfl),
    dr.hasDerivWithinAt.congr_of_eventuallyEq ?_ (sc _ le_rfl e.field.2.le)⟩
  · filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds e.field.1)] with h u g
    exact lc h (Set.mem_Ioi.mp g).le (Set.mem_Iio.mp u).le
  · filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds e.field.2)] with h u g
    exact sc h (Set.mem_Ioi.mp u).le (Set.mem_Iio.mp g).le

end Z8
end HH
