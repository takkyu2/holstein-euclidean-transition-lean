module

public import Holstein.AtlasCover
public import Holstein.ChartPoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


def Origin (o : Option Bool) (d : ℕ) (a : Bool) : Book o → Prop :=
  match o with
  | none => Bias d a
  | some b => fun _ => a = b

structure Frame (a : Bool) (d : ℕ) (R : Book ρ₀) (v : ℝ) : Prop where
  choice : Origin ρ₀ d a R
  limit : Fits R
  cold : 1000000 ≤ R.c
  span : |v| ≤ 3

def Covers (d : ℕ) (m : ℕ) (c t k : ℝ) (a : Bool) :=
  ∃ ρ₀ : Option Bool, ∃ R : Book ρ₀, ∃ v : ℝ,
    R.c = c ∧ Frame a d R v ∧ Sharp R m t ∧ k = R.h m + v/scale R m

theorem covered (b : 1000000 ≤ D.c) (r : D.r = Ratio d D.c D.x D.y D.s) (a : Bool) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k ∈ area, 2500*D.c ≤ turn a (mark D m k) →
      Covers d m D.c t k a := by
  filter_upwards [exterior b r a,eventually_gt_atTop 0] with m y l
  let : NeZero m := ⟨l.ne'⟩
  filter_upwards [y] with t p k g w
  rcases p k g w with ⟨R,h,f,z,u⟩|⟨R,h,i,z,u⟩
  · refine ⟨some a,R,_,h,⟨rfl,f,by rw [h];exact b,z.trans (by norm_num : (1:ℝ) ≤ 3)⟩,u,?_⟩
    rw [mark,mul_div_cancel_right₀ _ (gt R _).ne'];ring
  refine ⟨none,R,_,h,⟨i,fits R,by rw [h];exact b,z⟩,u,?_⟩
  rw [mark,mul_div_cancel_right₀ _ (gt R _).ne'];ring

theorem split (b : 1000000 ≤ D.c) (r : D.r = Ratio d D.c D.x D.y D.s) (a : Bool) :
    ∀ᶠ m in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ Wall.Model.middle (32*D.c),
      ∀ k ∈ area, (if a then Z8.tuned D m u < k else k < Z8.tuned D m u) →
      (∃ v ∈ zone (32*D.c), k = Z8.tuned D m v ∧ (if a then u < v else v < u)) ∨
        Covers d m D.c t k a := by
  filter_upwards [covered b r a] with m j _
  filter_upwards [j] with t w u p k g h
  by_cases e : 2500*D.c ≤ turn a (mark D m k)
  · exact Or.inr (w k g e)
  have y : k = Z8.tuned D m (mark D m k) := by
    change k = D.h m + mark D m k / scale D m
    rw [mark,mul_div_cancel_right₀ _ (gt D m).ne'];ring
  have l : StrictMono (Z8.tuned D m) := fun _ _ i =>
    add_lt_add_right (div_lt_div_of_pos_right i (gt D _)) _
  rw [y] at h
  have q : if a then u < mark D m k else mark D m k < u := by
    cases a
    · exact l.lt_iff_lt.mp h
    exact l.lt_iff_lt.mp h
  refine Or.inl ⟨_,?_,y,q⟩
  unfold Wall.Model.middle rangeField at p
  unfold zone rangeField
  cases a <;> simp only [turn,Bool.false_eq_true,↓reduceIte] at q e <;>
    constructor <;> linarith [p.1,p.2]

end Atlas
end HH
