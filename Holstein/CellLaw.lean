module

public import Holstein.MinimaZ

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h z w u r : ℝ}

theorem edge_costs (hD : D ∈ Icc (7:ℝ) 8) (hc : 0 < c)
    (hw : 1023/1024 ≤ w) (hu : 17/20 ≤ u)
    (hz : u-z ∈ Icc (4/5:ℝ) (9/10)) (hr : 1/3 < r) (e : r^2 ≤ 1-u^2) :
    costs D c z w u r := by
  have p : 1/6 ≤ w^2-(u-z)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 9/10+(u-z) by linarith [hz.1])]
  have q : 1 ≤ D*(w^2-(u-z)^2) := by nlinarith [hD.1]
  have i : 3*r^2 ≤ D*(w^2-(u-z)^2) := by nlinarith
  have j : r^2 ≤ 2*D*w^2 := by
    nlinarith [hD.1,mul_nonneg (by linarith [hD.1] : 0 ≤ D-7) (sq_nonneg w)]
  dsimp only [costs,edgeC,edgeCS,edgeS]
  exact ⟨by nlinarith [mul_pos hc (by nlinarith : 0 < r^2-1/10)],by ring,
    by linarith only [mul_le_mul_of_nonneg_left i hc.le],
    by linarith only [mul_le_mul_of_nonneg_left j hc.le]⟩

theorem cell_law (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c) : CellLaw D c := by
  obtain ⟨H,hH,e,l,r⟩ := gap_cross hD hc
  have hp : 0 < H := by linarith [hD.1,hH.1]
  have hh : H ∈ Icc 0 (D-1/32) := ⟨hp.le,hH.2.le⟩
  have hg : √(D^2-1) < H := by
    by_contra! f
    have q := positive_shift hD hc
    rcases f.eq_or_lt with t|t
    · rw [← t,e] at q
      linarith
    exact q.not_ge (r _ t).le
  have h1 := Ioo_subset_Icc_self hH
  refine ⟨radius c,H,bestPole D c,radius_band hc,congrArg tanh (root_eq (by linarith : 4 < c)),
    hH,⟨hg,shift_upper hD hc h1 e⟩,?_,?_⟩
  · intro x hx
    have a := best_win D c x
    have f := a.fixed hD hc hx
    exact ⟨a.1.1,a.1.2,f.1,f.2,(latitude_len hD hc hx).2.2.1,
      fun _ _ => full_classification hD hc hx e l r⟩
  have s : costS D c (radius c) =ᶠ[𝓝 H] paired D c := by
    filter_upwards [Ioo_mem_nhds hp hH.2] with x hx using
      paired_eq hD hc (Ioo_subset_Icc_self hx)
  have w := (best_win D c H).1
  have f : 17/20 ≤ H/(D+1) := by
    rw [le_div_iff₀ (by linarith [hD.1])]
    linarith [hD.1,hH.1]
  obtain ⟨_,_,a,b⟩ := latitude_len hD hc hh
  have d := latent_bounds hD hc h1
  refine ⟨(sub_eq_zero.mp e).symm.trans s.self_of_nhds.symm,?_,
    (paired_deriv _ _ _).congr_of_eventuallyEq s,excess_bounds hD hc hh,d,
    edge_costs hD (by linarith) (by linarith [w.1.1,w.2.2]) f d a ?_⟩
  · have t := polar_deriv hD hc (show H ∈ Ioo 0 (D-1/32) from ⟨hp,hH.2⟩)
    convert t using 1 <;> try rfl
    unfold axisSum
    ring
  rw [b]
  nlinarith [(radius_band hc).1,(radius_band hc).2]

end Cell
end HH
