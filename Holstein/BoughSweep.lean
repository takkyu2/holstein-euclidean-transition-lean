module

public import Holstein.BoughTwig

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard Period
variable {ρ₀ : Option Bool} {d L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (t : 0 < S.t)
    (z : Period.Sites d L → Sew.Tag) {ε : ℝ} (u : Accurate S ε)
    (m : Within (radius S.D) z) (l : ∀ i, (z i).angle = 0)
variable {R A C : Finset (Period.Sites d L)} {r : ℝ} {b : Bool} {σ : Fin 6}
    (p : Seam.Pick v σ b R) (x : Period.Roads d L → ℝ)

include v h e a t u m l p
theorem sweep (w : A ∪ R ⊆ C) (s : 0 ≤ r) (j : ε * Board.charge S.D ≤ r^2/4) :
    ‖mob (fun T => bare (streets d L) (A ∪ T) S z (fun i => (x i:ℂ))) R‖ ≤
      Shard.background S.D ^ C.card * r^R.card := by
  let g := streets d L
  obtain ⟨q,K⟩ := vertical v h e p x
  have k (i) (j : i ∈ touch g R) : q (g i).1 - q (g i).2 = x i :=
    K i (inside v e p i ((mem_touch ..).mp j))
  let y := pose q z
  have area : Within (radius S.D) y := shell S z q m l
  let M := cut v e p (A ∪ R)
  have H : M.Good R := Shard.good v e p a subset_union_right
  have J₀ : M.Outside (stay g x q) := by
    intro i w
    simp only [stay,g,K i w,sub_self,Complex.ofReal_zero]
  have J : M.Y.card ≤ 6*C.card := (touch_size v _).trans (Nat.mul_le_mul_left _ (card_le_card w))
  let c := toll g S.D z (fun i => (x i:ℂ))
  have n := street_neat d h
  refine M.stacked A S y u n area H t J (stay g x q) (by intro i;simp [stay])
    J₀ (∏ i ∈ M.Y, fee g A S y c i)
    (tax A M.Y u n area c (toll_bound g z x S.D)) (step g A S y)
    (fun i _ => factor A u n area (touch_size v) i) _ ?_ s (fun _ _ => j)
  exact fun T a => mount g A S z x q l k (independent v h p) a (valid u n area)

end Bough
end HH
