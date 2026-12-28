module

public import Holstein.FullBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical


variable {T : Type} [Fintype T] [Nonempty T] {B : ℝ}

def pureSet (a : Phase.Color) (x : V → S) := ∀ i, M.col (x i) = a

theorem pure_bound (h : M.LocalBound B) (c : M.dirs.card ≤ 3)
    (φ : T → S) (i : Function.Injective φ) (g : ∀ t, M.col (φ t) = a) :
    size V * (log (size T) - 4*B) ≤ log (normZ (M.energy univ) (M.pureSet a)) := by
  have t : ∑ _ : V → T, exp (-(size V*(4*B))) ≤ normZ (M.energy univ) (M.pureSet a) := by
    let f := fun x : V → T => φ ∘ x
    have r : Function.Injective f := fun x y e => funext fun j => i (congrFun e j)
    refine sum_le_sum_of_injOn f r.injOn (subset_univ _) ?_ (fun _ _ _ => share_nn ..)
    intro x _
    rw [share,ite_eq_left (show M.pureSet a (f x) from fun _ => g _),exp_le_exp]
    exact (abs_le.mp (M.raw_bound h c (f x))).1
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow] at t
  have x := log_le_log (mul_pos (pow_pos (size_pos T) (Fintype.card V)) (exp_pos _)) t
  rw [log_mul (pow_ne_zero _ (size_pos T).ne') (exp_pos _).ne',log_pow,log_exp] at x
  unfold size at *
  linarith only [x]

theorem lower_bound (h : M.LocalBound B) (c : M.dirs.card ≤ 3) (b : 0 ≤ δ)
    (φ : T → S) (i : Function.Injective φ) (g : ∀ t, M.col (φ t) = a)
    (l : M.Maximizer a δ p) :
    log (size T) - 4*B ≤ M.price a δ := by
  let P := M.pureSet a
  have r : ∃ x, P x := ⟨fun _ => φ (Classical.arbitrary _),fun _ => g _⟩
  let q := boltz (M.energy univ) P r
  have e : M.Concentrated univ a δ q := by
    intro j _
    refine le_trans (q.bound ?_) b
    intro x u
    have f := (supported (M.energy univ) r x).mp u
    simp [f j]
  apply le_of_mul_le_mul_left _ (size_pos V)
  refine (M.pure_bound h c φ i g).trans ?_
  rw [← M.price_formula l,← boltz_exact _ r]
  simpa only [payoff,info,cyl_full,q] using l.2 q e

end Model

end Wall
end HH
