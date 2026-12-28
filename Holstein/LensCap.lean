module

public import Holstein.LensRemoval

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable (p : Seed d N L S v)

variable {u w : Picks S (Sites d L)} {x y : Config d N L}

theorem local_eq {A : Finset (Sites d L)}
    (h : ∀ i ∈ (grid p.hi L).halo A, w i = u i ∧ x i = y i) :
    marks S v w x A = marks S v u y A := by
  apply mob_eq
  intro I s
  have q := biUnion_subset_biUnion_of_subset_left (grid p.hi L).stars s
  have g (i : Sites d L) (f : i ∈ (grid p.hi L).halo I) :
      observe S v w x i = observe S v u y i := by
    simp only [observe,(h i (q f)).1,(h i (q f)).2]
  exact congrArg Complex.re (Shard.support _ _ _ _ (fun _ t =>
    ⟨g _ (both_near p.hi t).1,g _ (both_near p.hi t).2⟩))

def cap : ℝ := 3^14

theorem cap_pos : 0 < cap := by unfold cap;positivity

include p in
theorem ticket_le (w : Picks S (Sites d L)) (x : Config d N L) {i j : Sites d L}
    (h : ∀ l, l ≠ i → l ≠ j → w l = none) (A : Finset (Sites d L)) :
    Net.ticket dust (marks S v w x) A ≤ cap * Net.ticket dust (Sheet.localF S v x) A := by
  let G := grid p.hi L
  let B := G.halo {i,j}
  have f : B.card ≤ 14 := (G.halo_size _).trans (by
    have q := card_insert_le i {j}
    rw [card_singleton] at q
    omega)
  have e := inflated p (fun _ => none) x
  rw [empty_marks] at e
  have l (C : Finset (Sites d L)) (g : Disjoint C B) :
      marks S v w x C = Sheet.localF S v x C := by
    rw [← empty_marks]
    refine local_eq p fun a k => ⟨h a ?_ ?_,rfl⟩
    all_goals
      obtain ⟨y,r,q⟩ := G.halo_mem.mp k
      rintro rfl
      exact disjoint_left.mp g r (G.halo_mem.mpr ⟨_,by simp,G.sym q⟩)
  rw [Net.ticket,Net.ticket,mul_left_comm cap]
  refine mul_le_mul_of_nonneg_left ?_ (Net.coin_nn dust_pos (by linarith [dust_le]) _)
  exact (change_bound (inflated p w x) e B A (fun C g _ => by rw [Net.inflate,l C g];rfl)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)) f)
      (G.healthy e _).1.le)

end Lens
end HH
