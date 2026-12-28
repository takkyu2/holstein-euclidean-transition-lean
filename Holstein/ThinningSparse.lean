module

public import Holstein.ThinningLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : Net V} {w : Finset V → ℝ} {p : ℝ} {A B C D : Finset V} {i j : V}

theorem drop_ticket (hp : 0 < p) (hl : p ≤ 1/2) (h : G.Light (inflate p w))
    (u : i ∈ A) :
    ticket p w A ≤ (3*p) * ticket p w (A.erase i) := by
  have r := (abs_le.mp ((G.healthy h A).2 i)).2
  have f : partition (inflate p w) A / partition (inflate p w) (A.erase i) ≤ 3/2 := by
    unfold ratio at r; linarith only [r]
  rw [div_le_iff₀ (G.healthy h _).1] at f
  have n : coin p A ≤ 2*p*coin p (A.erase i) := by
    have b : (univ \ A.erase i).card = (univ \ A).card + 1 := by
      have x := card_sdiff_add_card_eq_card (subset_univ A)
      have y := card_sdiff_add_card_eq_card (subset_univ (A.erase i))
      have z := card_erase_add_one u
      omega
    rw [coin,coin,b,pow_succ,← card_erase_add_one u,pow_succ]
    have v := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(1-p) by linarith)
      (show 0 ≤ p^(A.erase i).card*p*(1-p)^(univ \ A).card from
        mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    linarith only [v]
  unfold ticket
  exact (mul_le_mul n f (G.healthy h _).1.le
    (mul_nonneg (by positivity) (coin_nn hp (by linarith) _))).trans_eq (by ring)

theorem drop_subset (hp : 0 < p) (hl : p ≤ 1/2) (h : G.Light (inflate p w))
    (s : B ⊆ A) : ticket p w A ≤ (3*p)^B.card * ticket p w (A \ B) := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i B d ih =>
    obtain ⟨u,f⟩ := insert_subset_iff.mp s
    have b : B ⊆ A.erase i := subset_erase.mpr ⟨f,d⟩
    rw [card_insert_of_notMem d,pow_succ',mul_assoc,show A \ insert i B = A.erase i \ B
      by ext; simp; tauto]
    exact (drop_ticket hp hl h u).trans (mul_le_mul_of_nonneg_left (ih b) (by positivity))

end Gas.Net
end HH
