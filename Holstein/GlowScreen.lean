module

public import Holstein.GlowQuarter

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

def contained (U V : Field d L → ℝ) (m : List (Field d L))
    (A : Finset (Roads d L)) := ∀ v : Field d L, (∀ e ∈ A, v e = 0) → Local m U V v

theorem barrier (a : 1 ≤ d) (b : d ≤ 3) (h : 4*(zoom*r+1)<L) (j : 1 ≤ r)
    (u : A ⊆ box z r)
    (g : ∀ x, sep x z ≤ zoom*r+1 → pole x ∈ space (l++m))
    (c : ∀ v ∈ J, ∀ x, sep x z ≤ zoom*r+1 → ∀ i j, curl v x i j = 0)
    (w : ∀ v ∈ J, limitTo A v ∈ I) (p : contained U V m A) :
    Screen I J l m U V := by
  intro v y t
  refine ⟨limitTo A v,w _ y,quarter a b h j u ?_ (c _ y),p _ ?_⟩
  · intro x f
    rw [← star]
    exact ((space (l++m)).mem_orthogonal' _).mp t _ (g _ f)
  intro e f
  rw [PiLp.sub_apply,val_on f,sub_self]

end Glow
end HH
