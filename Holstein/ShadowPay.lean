module

public import Holstein.ShadowSize
public import Holstein.ShadowRadius

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}
open Web
variable {t r : Z8.Box d L} {z : Z8.Box d L → ℝ}

variable {f : Z8.Box d L → ℝ}

theorem shadow_range (h : t ∈ M.dirs) (a : M.Smooth f) (b : ∀ i j, f i-f j ≤ L)
    (p : i ∈ M.footprint t E) (q : j ∈ M.footprint t E) :
    f i-f j ≤ 5*E.card := by
  by_cases k : 2*E.card < L
  · obtain ⟨g,u⟩ := M.in_shade p
    obtain ⟨m,l,w⟩ := u k
    obtain ⟨n,v,y⟩ := (M.in_shade q).2 k
    have x : |f (i+m • t)-f (j+n • t)| ≤ 3*E.card := M.plate_radius a g w y
    linarith only [(abs_le.mp x).2,(abs_le.mp (M.many_smooth a h i m)).2,
      (abs_le.mp (M.many_smooth a h j n)).1,show (m:ℝ) ≤ E.card by exact_mod_cast l.le,
      show (n:ℝ) ≤ E.card by exact_mod_cast v.le]
  have r : (L:ℝ) ≤ 2*E.card := by exact_mod_cast (not_lt.mp k)
  linarith [b i j,Nat.cast_nonneg (α:=ℝ) E.card]

theorem shadow_pays (v : d ≤ 3) (h : t ∈ M.dirs)
    (a : M.Smooth f) (b : ∀ i j, f i-f j ≤ L) :
    Pays (M.footprint t) f rate := by
  intro E i p j q
  exact affordable (card_pos.mpr (M.in_shade p).1.1)
    (by exact_mod_cast M.footprint_size v p) (M.shadow_range h a b p q)

end Wall.Model
end HH
