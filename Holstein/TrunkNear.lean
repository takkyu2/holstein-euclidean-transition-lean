module

public import Holstein.TrunkBillData
public import Holstein.TrunkCover
public import Holstein.TrunkSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}

def fare (x : Sites d L) (A : Finset (Sites d L)) :=
  4097*(ticket x (insert x A) : ℝ)

theorem fare_sum (j : d ≤ 3) (x : Sites d L) :
    ∑ A : Finset (Sites d L), exp (-fare x A) ≤ 4 := by
  let F (A : Finset (Sites d L)) := exp (-(4097*(ticket x A : ℝ)))
  let S := univ.filter (fun A : Finset (Sites d L) => x ∈ A)
  have a : ∑ A ∈ S, F A ≤ 2 := ticket_sum j x
  have e : ∑ A ∈ S, exp (-fare x A) ≤ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) a
    intro A t
    unfold F
    rw [fare,insert_eq_of_mem (mem_filter.mp t).2]
  have u : Set.InjOn (insert x) (↑(univ \ S) : Set (Finset (Sites d L))) := by
    intro A i B h v
    have y : x ∉ A := by simpa [S] using i
    have z : x ∉ B := by simpa [S] using h
    simpa [y,z] using congrArg (fun C : Finset (Sites d L) => C.erase x) v
  have t : (univ \ S).image (insert x) ⊆ S := by
    intro A h
    obtain ⟨B,_,rfl⟩ := mem_image.mp h
    simp [S]
  have g := (sum_le_sum_of_subset_of_nonneg (f:=F) t fun _ _ _ => (exp_pos _).le).trans a
  rw [sum_image u] at g
  rw [← sum_sdiff (subset_univ S)]
  exact (add_le_add g e).trans (by norm_num)

theorem Tight.near_ticket (p : Tight b μ (neutral q) A) (h : 3 ≤ L)
    (t : Loop.encodes F q) (w : Loop.marks q ⊆ A) (i : near x (rank b μ A) A) :
    (ticket x (insert x A) : ℝ)+2*rank b μ A ≤ labor b μ A + 4*(A.card:ℝ) + 512*‖F‖^2 := by
  obtain ⟨z,f,e⟩ := i
  obtain ⟨m,r,g,a,c⟩ := (p.fuel h t w).walk f
  rw [← mul_sum,energy_total] at c
  have v := ticket_le ((Walk.stand (x:=x)).join g)
  rw [singleton_union,Loop.reverse x z] at v
  have j : jump (sep z x) ≤ rank b μ A + 1 :=
    jump_le.mpr (by have := outer_space (show rank b μ A < rank b μ A + 1 by omega);omega)
  have o : ticket x (insert x A) + 2*rank b μ A ≤
      4*rank b μ A + r + 4*A.card := by omega
  have y := (Nat.cast_le (α:=ℝ)).mpr o
  push_cast at c y
  linarith only [c,y]

end Trunk
end HH
