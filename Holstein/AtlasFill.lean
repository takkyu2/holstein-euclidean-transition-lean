module

public import Holstein.AtlasPure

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

theorem fill (p : StrictMono f) {u v : ℕ → ℝ} (P : ℕ → ℝ → Prop)
    (g : ∀ᶠ n in atTop, P (f n) (u n)) (r : ∀ᶠ n in atTop, P n (v n)) :
    ∀ᶠ n in atTop, P n (Function.extend f u v n) := by
  obtain ⟨m,h⟩ := eventually_atTop.1 g
  filter_upwards [eventually_ge_atTop (f m),r] with n a b
  by_cases j : ∃ i, f i = n
  · obtain ⟨i,rfl⟩ := j
    rw [p.injective.extend_apply]
    exact h i (p.le_iff_le.mp a)
  rw [Function.extend_apply' u v n j]
  exact b

theorem join_seq (p : StrictMono f) {u v : ℕ → ℝ} {l : Filter ℝ}
    (g : Tendsto u atTop l) (r : Tendsto v atTop l) :
    Tendsto (Function.extend f u v) atTop l := by
  intro S w
  exact fill p (fun _ x => x ∈ S) (g w) (r w)

def scale (D : Book ρ₀) (m : ℕ) := D.c * size (Fin m) * Period.slope D

def mark (D : Book ρ₀) (m : ℕ) (k : ℝ) := (k - D.h m)*scale D m

theorem gt (D : Book ρ₀) (m : ℕ) [NeZero m] : 0 < scale D m :=
  mul_pos (mul_pos D.positive (size_pos _)) D.slope

theorem grow (D : Book ρ₀) : Tendsto (scale D) atTop atTop :=
  (size_limit.const_mul_atTop D.positive).atTop_mul_const D.slope

theorem sign_again (a : Bool) (x : ℝ) : turn a (turn a x) = x := by cases a <;> simp [turn]

theorem restore (D : Junction) (m : ℕ) [NeZero m] (a : Bool) (x : ℝ) :
    D.h m + turn a (turn a (mark D m x)) / scale D m = x := by
  rw [sign_again,mark,mul_div_cancel_right₀ _ (gt D m).ne']
  ring

theorem seed (D : Junction) (a : Bool) :
    Tendsto (remote D a (fun n => √(scale D n))) atTop (𝓝 D.H) := by
  have g := (Real.tendsto_sqrt_atTop.comp (grow D)).inv_tendsto_atTop
  have z : Tendsto (fun n => √(scale D n) / scale D n) atTop (𝓝 0) := by
    refine g.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n e
    let : NeZero n := ⟨e.ne'⟩
    dsimp
    rw [inv_eq_iff_eq_inv]
    have y := gt D n
    have m := Real.sq_sqrt y.le
    have := sqrt_pos.2 y
    field_simp
    nlinarith
  change Tendsto (fun n => D.h n + turn a √(scale D n) / scale D n) _ _
  cases a
  · simpa only [turn,Bool.false_eq_true,↓reduceIte,neg_div,neg_zero,add_zero]
      using D.center.1.add z.neg
  simpa only [turn,↓reduceIte,add_zero] using D.center.1.add z

end Atlas
end HH
