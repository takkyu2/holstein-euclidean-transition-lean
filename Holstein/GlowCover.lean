module

public import Holstein.GlowFlats

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8 Wave
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}
variable {F : Field d L}
variable {I J : Submodule ℝ (Field d L)} {l m : List (Field d L)}
    {U V : Field d L → ℝ} {A : Finset (Roads d L)}
variable {B C : Finset (Roads d L)} {p : ℝ}

def Buffer (z : Sites d L) (r : ℕ) (l : List (Field d L)) (B : Finset (Roads d L)) :=
  box z (zoom*r+2) ⊆ B ∧ ∀ x, sep x z ≤ zoom*r+1 → pole x ∈ space l

theorem Buffer.no_curl (h : 3 ≤ L) (f : Buffer z r l B) (q : F ∈ flat B)
    (x : Sites d L) (a : sep x z ≤ zoom*r+1) (i j : Fin d) :
    curl F x i j = 0 := by
  have b (y : Sites d L) (i : Fin d) (u : sep y z ≤ zoom*r+2) : (y,i) ∈ B :=
    f.1 (mem_filter.mpr ⟨mem_univ _,u⟩)
  have u (i : Fin d) : sep (x+Period.shift i) z ≤ zoom*r+2 :=
    (sep_step h x z i).1.trans (Nat.add_le_add_right a _)
  exact flat_curl q i j (b _ _ (by omega)) (b _ _ (u i)) (b _ _ (by omega)) (b _ _ (u j))

theorem shield (a : 1 ≤ d) (b : d ≤ 3) (h : 4*(zoom*r+1)<L) (j : 1 ≤ r)
    (u : A ⊆ box z r) (f : Buffer z r (l++m) B) (g : C ⊆ A)
    (p : contained U V m A) :
    Screen (flat C) (flat B) l m U V := by
  have w : A ⊆ B := by
    intro e y
    exact f.1 (mem_filter.mpr ⟨mem_univ _,
      ((mem_filter.mp (u y)).2).trans ((Nat.le_mul_of_pos_left r
        (by norm_num [zoom] : 0 < zoom)).trans (by omega))⟩)
  exact barrier a b h j u f.2 (fun _ q => f.no_curl (by omega) q)
    (fun _ e => crop (g.trans w) g e) p

end Glow
end HH
