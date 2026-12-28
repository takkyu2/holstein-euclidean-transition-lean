module

public import Holstein.Compressibility
public import Holstein.JumpError

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Heat

/-- All inverse densities on a compact subinterval of the gap approach
the same field. A large derivative occurs inside that density interval. -/
def Rounding (d m : ℕ) [NeZero m] (t β u a b : ℝ) :=
  ∀ p q : ℝ, a < p → p < q → q < b → ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
    ∀ᶠ n in atTop,
      (∀ r ∈ Set.Icc p q, ∃! x, 1 + rho d m t β x n = r) ∧
      (∀ x, 1 + rho d m t β x n ∈ Set.Icc p q → |x-u| < ε) ∧
      ∃ x, 1 + rho d m t β x n ∈ Set.Ioo p q ∧
        R < β * vol (Index d m (n+3)) * fluctuation (wire d m (n+3)) t β x

variable {d m : ℕ} [NeZero m] {t β u a b : ℝ} {P : ℝ → ℝ}

theorem pinning (hc : Corner P (rho d m t β) u a b) (hb : 1 ≤ β) :
    Rounding d m t β u a b := by
  intro p q ha hp hq ε hε R
  let η := min ε ((q-p)/(2*(|R|+1)))
  have hpq : 0 < q-p := sub_pos.mpr hp
  have hy : 0 < η := lt_min hε (by positivity)
  have hl : ∀ᶠ y in 𝓝[<] u, y ∈ Set.Ioo (u-η) u :=
    Ioo_mem_nhdsLT (sub_lt_self u hy)
  have hr : ∀ᶠ y in 𝓝[>] u, y ∈ Set.Ioo u (u+η) :=
    Ioo_mem_nhdsGT (lt_add_of_pos_right u hy)
  obtain ⟨l,⟨ll,lu⟩,L⟩ := (hl.and (hc.2.2.1 (p-a) (sub_pos.mpr ha))).exists
  obtain ⟨r,⟨ru,rr⟩,H⟩ := (hr.and (hc.2.2.2.1 (b-q) (sub_pos.mpr hq))).exists
  filter_upwards [L,H] with n hn kn
  let f := meanCharge (wire d m (n+3)) t β
  have fl : f l < p-1 := by
    change |1+f l-a| < p-a at hn
    linarith only [(abs_lt.mp hn).2]
  have fr : q-1 < f r := by
    change |1+f r-b| < b-q at kn
    linarith only [(abs_lt.mp kn).1]
  have v := budget d m (show 3 ≤ n+3 by omega)
  have st : StrictMono f := density_strict v hb t
  have co : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (density_deriv v hb t x).continuousAt
  have inv : ∀ z ∈ Set.Icc p q, ∃ x ∈ Set.Ioo l r, f x = z-1 := by
    intro z hz
    exact intermediate_value_Ioo (lu.trans ru).le co.continuousOn
      (show z-1 ∈ Set.Ioo (f l) (f r) from
        ⟨by linarith only [fl,hz.1],by linarith only [fr,hz.2]⟩)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,hx⟩ := inv z hz
    refine ⟨x,show 1+f x = z by linarith only [hx],fun y hy => st.injective ?_⟩
    change 1+f y = z at hy
    linarith only [hx,hy]
  · intro x hx
    change 1+f x ∈ Set.Icc p q at hx
    have lx : l < x := st.lt_iff_lt.mp (by linarith only [fl,hx.1])
    have xr : x < r := st.lt_iff_lt.mp (by linarith only [fr,hx.2])
    have ey : η ≤ ε := min_le_left _ _
    exact abs_sub_lt_iff.mpr ⟨by linarith,by linarith⟩
  · obtain ⟨x,s,hx⟩ := inv p ⟨le_rfl,hp.le⟩
    obtain ⟨y,j,hj⟩ := inv q ⟨hp.le,le_rfl⟩
    have xy : x < y := st.lt_iff_lt.mp (by rw [hx,hj]; linarith)
    obtain ⟨w,hw,D⟩ := exists_hasDerivAt_eq_slope f _ xy co.continuousOn
      (fun w _ => density_deriv v hb t w)
    refine ⟨w,show 1+f w ∈ Set.Ioo p q from
      ⟨by linarith only [hx,st hw.1],by linarith only [hj,st hw.2]⟩,?_⟩
    rw [D,lt_div_iff₀ (sub_pos.mpr xy),hx,hj]
    have k := (le_div_iff₀ (by positivity : 0 < 2*(|R|+1))).mp
      (show η ≤ (q-p)/(2*(|R|+1)) from min_le_right _ _)
    have w₁ := mul_le_mul_of_nonneg_right (le_abs_self R) (sub_pos.mpr xy).le
    have w₂ := mul_lt_mul_of_pos_left (show y-x < 2*η by linarith [s.1,j.2])
      (show 0 < |R|+1 by positivity)
    linarith only [w₁,w₂,k,xy]

def Located (q : ℝ → ℕ → ℝ) (u a b : ℝ) :=
  ∀ p ∈ Set.Ioo a b, ∀ x : ℝ,
    ((∀ y < x, ∀ᶠ n in atTop, 1+q y n < p) ∧
      (∀ y > x, ∀ᶠ n in atTop, p < 1+q y n)) ↔ x = u

theorem Rounding.located (r : Rounding d m t β u a b) (hb : 1 ≤ β) :
    Located (rho d m t β) u a b := by
  intro p hp
  obtain ⟨q,i,j⟩ := exists_between hp.2
  have hits (ε : ℝ) (h : 0 < ε) : ∀ᶠ n in atTop,
      ∃ z, 1+rho d m t β z n = p ∧ |z-u| < ε := by
    filter_upwards [r p q hp.1 i j ε h 0] with n w
    obtain ⟨z,g,_⟩ := w.1 p ⟨le_rfl,i.le⟩
    exact ⟨z,g,w.2.1 z (g.symm ▸ (show p ∈ Set.Icc p q from ⟨le_rfl,i.le⟩))⟩
  have left (y) (l : y < u) : ∀ᶠ n in atTop, 1+rho d m t β y n < p := by
    filter_upwards [hits _ (sub_pos.mpr l)] with n w
    obtain ⟨z,g,f⟩ := w
    rw [← g]
    exact add_lt_add_right ((density_strict (budget d m (show 3 ≤ n+3 by omega)) hb t)
      (show y < z by linarith only [(abs_lt.mp f).1])) _
  have right (y) (l : u < y) : ∀ᶠ n in atTop, p < 1+rho d m t β y n := by
    filter_upwards [hits _ (sub_pos.mpr l)] with n w
    obtain ⟨z,g,f⟩ := w
    rw [← g]
    exact add_lt_add_right ((density_strict (budget d m (show 3 ≤ n+3 by omega)) hb t)
      (show z < y by linarith only [(abs_lt.mp f).2])) _
  intro x
  constructor
  · rintro ⟨w,h⟩
    rcases lt_trichotomy x u with l|l|l
    · obtain ⟨z,f,g⟩ := exists_between l
      obtain ⟨_,k,b⟩ := ((h z f).and (left z g)).exists
      exact (k.not_ge b.le).elim
    · exact l
    obtain ⟨z,f,g⟩ := exists_between l
    obtain ⟨_,k,b⟩ := ((w z g).and (right z f)).exists
    exact (k.not_ge b.le).elim
  rintro rfl
  exact ⟨left,right⟩

theorem Corner.singular {q : ℝ → ℕ → ℝ} (r : Corner P q u a b) (h : a < b) :
    ¬DifferentiableAt ℝ P u := by
  intro g
  have l := (r.1.derivWithin (uniqueDiffWithinAt_Iio u)).symm.trans
    (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio u))
  have j := (r.2.1.derivWithin (uniqueDiffWithinAt_Ioi u)).symm.trans
    (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u))
  linarith only [l,j,h]

def Pinned (d m : ℕ) [NeZero m] (c t h z v : ℝ) :=
  let β := beta c m t
  ∃ P : ℝ → ℝ, (∀ μ, Tendsto (press d m t β μ) atTop (𝓝 (P μ))) ∧
    ConvexOn ℝ Set.univ P ∧ (∀ μ, P μ = P (-μ)) ∧
    (∀ n, rho d m t β 0 n = 0) ∧
    ∃ a b, Gap c z v a b ∧ Corner P (rho d m t β) (field m t h) a b ∧
      Rounding d m t β (field m t h) a b ∧ Located (rho d m t β) (field m t h) a b ∧
      ¬DifferentiableAt ℝ P (field m t h) ∧ |(b-a)-limitingJump| ≤ jumpError c

theorem CornerAt.pin {c h z v H : ℝ} (p : CornerAt d m c t h z v)
    (b : 1 ≤ beta c m t) (hh : H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c)) (s : v = H/(Δ+1))
    (u : z ∈ Set.Icc 0 (exp (-(c/32)))) : Pinned d m c t h z v := by
  obtain ⟨P,l,y,e,n,i,j,g,o⟩ := p
  have r := pinning o b
  exact ⟨P,l,y,e,n,i,j,g,o,r,r.located b,
    o.singular (by linarith only [g.2.1,g.2.2.1]),g.error hh s u⟩

end Z8
end HH
