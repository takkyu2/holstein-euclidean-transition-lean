module

public import Holstein.TiltRise
public import Holstein.TriLocal
public import Holstein.TriTail

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}

def atCost (D : Junction) (d m : ℕ) [NeZero m] (t u : ℝ) (n K : ℕ) :=
  atSection d m D.c t (tunedField (Fin m) D.c (D.h m) (Period.slope D) u) n K -
    Period.fieldBase D*u

theorem section_floor (D : Junction) (hc : 1000000 ≤ D.c) (ht : 0 < t) (hb : 1 ≤ beta D.c m t)
    (w : DensityStep d m D.c t (atTilt m D.c (D.h m) t (Period.slope D) u) (zc D.x D.y) D.s.1)
    (e : v ≠ u) :
    ∀ᶠ n in atTop, ∀ᶠ K in atTop,
      max (v-u) 0 - 4*tolerance D.c*|v-u| <
        atCost D d m t v n K - atCost D d m t u n K := by
  let C := fun w => tunedField (Fin m) D.c (D.h m) (Period.slope D) w
  let f := fun n w => perCell d m D.c t (C w) n - Period.fieldBase D*w
  have h (w : ℝ) : Tendsto (fun n => f n w) atTop
      (𝓝 (residual d m D.c (D.h m) t (Period.slope D) (zc D.x D.y) w)) :=
    (perCell_limit d m t (C w) hb).sub_const _
  have y (n) (w : ℝ) : Tendsto (fun K => atCost D d m t w n K) atTop (𝓝 (f n w)) :=
    (sections_limit d m n t (C w) hb).sub_const _
  filter_upwards [((h v).sub (h u)).eventually_const_lt (tilt_rise D hc ht hb w e)] with n g
  exact ((y n v).sub (y n u)).eventually_const_lt g

theorem realize_cost (D : Junction) (n K : ℕ) {N : ℕ} [NeZero N] (s : 2*m < N)
    (b : d ≤ 3) (r : D.r = Ratio d D.c D.x D.y D.s) (ht : 0 < t)
    {f : Gas.Activities d N (n+3)} (a : Gas.Diagram D.c b (Gas.activities f))
    (i : Period.Realized ⟨D,m,K,t⟩ f) (g : u ∈ zone (32*D.c)) :
    atCost D d m t u n K =
      (ensemble D.meet (Gas.remainder b (Gas.activities f)) u).pressure +
        Period.offsetW ⟨D,m,K,t⟩ N d := by
  let R : Run := ⟨D,m,K,t⟩
  have : NeZero R.m := inferInstanceAs (NeZero m)
  have l := (Period.at_section R d n u).trans
    (Period.balance R s r (show 3 ≤ n+3 by omega) ht a i u g)
  exact sub_eq_of_eq_add l

end Z8
end HH
