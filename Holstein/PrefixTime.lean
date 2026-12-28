module

public import Holstein.CenterMoment

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace


variable {I : Type} [Fintype I] [DecidableEq I] {H U A : Op I}
    {β C M ρ : ℝ} {q : Schedule I}

theorem main_unit {E : I → ℝ} {P : COp I} {r : Slots I} (v : 0 ≤ M)
    (w : Clean E M r) (k : duration r = 1) (d : UnitBound P)
    (u : ∀ x l, r = x::l → ρ ≤ x.1) :
    ‖trace (product E r * P) - trace (ray E 1 * (P * pieces r))‖ ≤
      Transport.charge E M ρ r.length := by
  have h := accumulate v w d (show (0:ℝ) ≤ 0 from le_rfl) (by rw [zero_add,k])
    (ρ:=ρ) (fun x l e => by rw [zero_add];exact u _ _ e)
  simpa only [Complex.ofReal_zero,ray_zero,Matrix.one_mul] using h

theorem move_prefix (a : Hᵀ = H) (b : Resolves H U) (v : 0 ≤ M)
    (p : 0 ≤ β) (d : Regular H C q) (s : (q.map Prod.fst).sum = 1)
    (z : 4 * exp (1+M) * (β*C) ≤ 1) (t : Bnd A 1)
    (u : ∀ x l, q = x::l → ρ ≤ x.1) :
    |trace (evolve H β q * A) - trace (kernel H β * (A * static q))| ≤
      q.length * (error M ρ * Z H U β) := by
  have w : Clean (spec H U β) M (imageWord U q) := by
    intro x hx
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h,l,g⟩ := d y j
    exact ⟨h,coord_unit b.1 l,thermal_small b p g z⟩
  have g : ∀ y l, imageWord U q = y::l → ρ ≤ y.1 := by
    intro y l h
    cases q with
    | nil => simp [imageWord] at h
    | cons f r =>
      rw [imageWord,List.map_cons,List.cons.injEq] at h
      rw [← h.1]
      exact u _ _ rfl
  have k := main_unit v w (by simpa [duration,imageWord,Function.comp_def] using s)
    (coord_unit b.1 t) g
  have i := coord_kernel a b β 1
  rw [mul_one,Complex.ofReal_one] at i
  rw [← i,← coord_static b.1,← coord_mul b.1,← coord_mul b.1,← coord_evolve a b,
    ← coord_mul b.1,coord_trace b.1,coord_trace b.1,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Transport.charge,spec_trace] at k
  simpa only [imageWord,List.length_map] using k

omit [Fintype I] in
theorem duration_cap (q : Schedule I) (u : ℝ) :
    ((q++[(u,(1:Op I))]).map Prod.fst).sum = (q.map Prod.fst).sum + u := by simp

theorem regular_cap (d : Regular H C q) (w : 0 ≤ C) {u : ℝ} (l : 0 ≤ u) :
    Regular H C (q++[(u,1)]) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact d _ h
  rw [List.mem_singleton] at h
  subst x
  exact ⟨l,Bnd.one,by simpa [double,br] using (Bnd.zero (I:=I)).mono w⟩

theorem extra_time (q : Schedule I) (u : ℝ) :
    evolve H β (q++[(u,1)]) = evolve H β q * kernel H (β*u) := by simp [evolve]

theorem extra_static (q : Schedule I) (u : ℝ) :
    static (q++[(u,1)]) = static q := by simp [static]

end Moment
end HH
