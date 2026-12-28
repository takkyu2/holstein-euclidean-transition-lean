module

public import Holstein.StaticBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

def Masked (g : Cell.Spin → ℝ) := ∀ p ∈ states, |chargeRead g p| ≤ 1

theorem see_read (X : Type) [Fintype X] [DecidableEq X] (g : Cell.Spin → ℝ) :
    see (readOp X g) = diagonal (fun i => chargeRead g (point i)) := by
  rw [see,rot,commute_rot,Matrix.mul_assoc,(basis_ortho X).right,mul_one]
  ext i j
  simp only [pull_app,readOp,diagonal_apply,(Macro.join X).injective.eq_iff];rfl

theorem masked_bnd (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    {g : Cell.Spin → ℝ} (d : Masked g) : Bnd (readOp X g) 1 := by
  apply Bnd.diag zero_le_one
  intro i
  obtain ⟨j,rfl⟩ := (Macro.join X).surjective i
  exact d (point j) ⟨in_disk _,in_disk _⟩

theorem compare_term (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (c h C : ℝ) (p : Text) {f : Vec (Double X)} (a : see (eval X p) = diagonal f)
    (b : ∀ i, |f i - mono p (point i)| ≤ C / size X)
    {g : Cell.Spin → ℝ} (d : Masked g) :
    |reading X c h (readOp X g * eval X p) -
      observe X c h (fun t => chargeRead g t * mono p t)| ≤ C / size X := by
  have e : see (readOp X g * eval X p) =
      diagonal (fun i => chargeRead g (point i) * f i) := by
    rw [see_mul,see_read,a,diagonal_mul_diagonal]
  rw [read_diag e,observe,onGrid,onGrid,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i : Double X, sample c h i * (C / size X) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (sample_nn ..),abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) (d _ ⟨in_disk _,in_disk _⟩)).trans (b i))
        (sample_nn ..)
    _ = _ := by rw [← Finset.sum_mul,sample_sum,one_mul]

theorem uniform_static {p : Text} (z : total p = 0) :
    ∃ C D : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X],
      ∀ c h : ℝ, ∀ g : Cell.Spin → ℝ, Masked g →
      |reading X c h (readOp X g * eval X p) -
        observe X c h (fun t => chargeRead g t * mono (p.map canon) t)| ≤
          C * dis X c h + D / size X := by
  obtain ⟨r,w,k⟩ := permute_neutral p z
  obtain ⟨C,b⟩ := (common_side p).trans (AtTrace.permute w)
  obtain ⟨D,j⟩ := of_chunks k
  refine ⟨C,D,fun X _ _ _ c h g d => ?_⟩
  have m : mono (p.map canon) = mono r :=
    funext fun _ => (w.map _).prod_eq
  obtain ⟨f,s,y⟩ := j X
  rw [m]
  exact (abs_sub_le _ (reading X c h (readOp X g * eval X r)) _).trans
    (add_le_add (b X _ _ _ (masked_bnd _ d)) (compare_term _ _ _ _ _ s y d))

end Moment
end HH
