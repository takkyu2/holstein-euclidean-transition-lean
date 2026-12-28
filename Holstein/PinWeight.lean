module

public import Holstein.Erasure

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


variable {B : ℝ}

def pressure := log (normZ (M.energy univ) (fun _ => True)) / size V

def coding (A : Finset V) (u : S) (x : V → S) :
    (V → S) × (A → S) := (paste A (fun _ => u) x,fun i => x i.val)

omit [AddCommGroup V] [Fintype S] [Fintype V] in
theorem coding_inj (A : Finset V) (u : S) : Function.Injective (coding A u) := by
  intro x y h
  obtain ⟨b,c⟩ := Prod.mk.inj h
  funext i
  by_cases r : i ∈ A
  · exact congrFun c ⟨i,r⟩
  · simpa [paste,r] using congrFun b i

theorem impose (h : M.LocalBound B) (c : M.dirs.card ≤ 3) (u : S)
    {P : (V → S) → Prop} (s : ∀ x, Same A x (fun _ => u) → P x) :
    normZ (M.energy univ) (fun _ => True) ≤
      normZ (M.energy univ) P * (Fintype.card S:ℝ)^A.card * exp (17*B*A.card) := by
  let W := M.energy univ
  let g := fun t : (V → S) × (A → S) => share W P t.1 * exp (17*B*A.card)
  have p : normZ W (fun _ => True) ≤ ∑ t, g t := by
    refine sum_le_sum_of_injOn (coding A u) (coding_inj A u).injOn (subset_univ _) ?_
      (fun _ _ _ => mul_nonneg (share_nn ..) (exp_pos _).le)
    intro x _
    have w := s _ (paste_in A (fun _ => u) x)
    change share W (fun _ => True) x ≤ share W P (paste A (fun _ => u) x) * _
    rw [share,ite_eq_left trivial,share,ite_eq_left w,← exp_add,exp_le_exp]
    exact M.erase_cost h c (paste_out A (fun _ => u) x).symm
  refine p.trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [g,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,
    Nat.cast_pow,← sum_mul,← mul_sum,W,normZ]
  ring

theorem pin_lower [Nonempty S] (h : M.LocalBound B) (c : M.dirs.card ≤ 3) (u : S)
    {P : (V → S) → Prop} (s : ∀ x, Same A x (fun _ => u) → P x) :
    M.pressure * size V ≤ log (normZ (M.energy univ) P) +
      (17*B + log (size S))*A.card := by
  have l : ∃ x, P x := ⟨_,s _ (fun _ _ => rfl)⟩
  have n : ∃ _ : V → S, True := ⟨fun _ => u,trivial⟩
  rw [pressure,div_mul_cancel₀ _ (size_pos _).ne']
  refine (Real.log_le_log (normZ_pos _ n) (M.impose h c u s)).trans_eq ?_
  have t := (normZ_pos (M.energy univ) l).ne'
  have b := (size_pos S).ne'
  unfold size at b ⊢
  rw [log_mul (mul_ne_zero t (pow_ne_zero _ b)) (exp_pos _).ne',
    log_mul t (pow_ne_zero _ b),log_pow,log_exp]
  ring

end Model

end Wall
end HH
