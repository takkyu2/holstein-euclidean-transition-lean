module

public import Holstein.AtlasFill

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


variable {f : ℕ → ℕ}

theorem side (D : Junction) (p : StrictMono f) (g : Tendsto h atTop (𝓝 k))
    (t : Tendsto (fun n => turn a (mark D (f n) (h n))) atTop atTop) (e : k ≠ D.H) :
    if a then D.H < k else k < D.H := by
  have j := D.center.1.comp p.tendsto_atTop
  have l := t.eventually (eventually_gt_atTop 0)
  cases a
  · apply lt_of_le_of_ne _ e
    refine le_of_tendsto_of_tendsto g j ?_
    filter_upwards [l,p.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n w r
    let : NeZero (f n) := ⟨r.ne'⟩
    have z : (h n - D.h (f n))*scale D (f n) < 0 := neg_pos.mp w
    by_contra! e
    exact z.not_ge (mul_nonneg (sub_nonneg.mpr e.le) (gt D _).le)
  apply lt_of_le_of_ne _ e.symm
  refine le_of_tendsto_of_tendsto j g ?_
  filter_upwards [l,p.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n w r
  let : NeZero (f n) := ⟨r.ne'⟩
  have z : 0 < (h n - D.h (f n))*scale D (f n) := w
  exact (sub_pos.mp ((mul_pos_iff_of_pos_right (gt D _)).mp z)).le

theorem remote_seq (D : Junction) (p : StrictMono f) (g : Tendsto h atTop (𝓝 D.H))
    (t : Tendsto (fun n => turn a (mark D (f n) (h n))) atTop atTop) :
    ∃ R : Book (some a), R.c = D.c ∧ Fits R ∧ ∀ᶠ n in atTop, R.h (f n) = h n := by
  let u (n) := turn a (mark D (f n) (h n))
  let v (n) := √(scale D n)
  have j : Tendsto v atTop atTop := Real.tendsto_sqrt_atTop.comp (grow D)
  let z := Function.extend f u v
  have r : ∀ᶠ n in atTop, remote D a z (f n) = h n := by
    filter_upwards [p.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n w
    let : NeZero (f n) := ⟨w.ne'⟩
    change D.h (f n) + turn a (Function.extend f u v (f n)) / scale D (f n) = _
    rw [p.injective.extend_apply];exact restore ..
  have q : Tendsto (remote D a z) atTop (𝓝 D.H) := by
    intro S b
    refine fill p (u:=u) (v:=v) (fun n x => D.h n + turn a x / scale D n ∈ S) ?_ (seed D a b)
    filter_upwards [g.eventually b,p.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n w l
    let : NeZero (f n) := ⟨l.ne'⟩
    dsimp only [u]
    rw [restore];exact w
  obtain ⟨R,c,j₀,w⟩ := adjacent D a (join_seq p t j) q
  exact ⟨R,c,j₀,by rw [w];exact r⟩

end Atlas
end HH
