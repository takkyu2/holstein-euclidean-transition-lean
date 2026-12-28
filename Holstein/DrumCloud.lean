module

public import Holstein.DrumRadius
public import Holstein.TrunkWatch

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}

abbrev Shifts (L n : ℕ) [NeZero L] := ↥(Loop.cube (0 : Sites 2 L) (outer n))

instance shift_ne (L n : ℕ) [NeZero L] : Nonempty (Shifts L n) :=
  ⟨⟨0,Loop.in_cube.mpr (by rw [sep_self];omega)⟩⟩

theorem moved (x : Sites 2 L) (u : Shifts L n) : sep (x+u.val) x ≤ outer n := by
  rw [offset];exact Loop.in_cube.mp u.property

theorem Layout.unique (q : Layout p) (i : α ∈ p) (g : γ ∈ p) (u : α.n = n)
    (v : γ.n = n) (h : sep x α.z ≤ 2*outer n) (j : sep x γ.z ≤ 2*outer n) :
    α = γ := by
  by_contra e
  have r := Loop.triangle α.z x γ.z
  rw [Loop.reverse α.z x] at r
  rcases Trunk.ordered q.order i g e with t|t
  · have b := t.2 _ (q.mid γ g)
    rw [u] at b;omega
  have b := t.2 _ (q.mid α i)
  rw [v,Loop.reverse] at b;omega

def Hit (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) :=
  ∃ a ∈ p, a.n = n ∧ sep x a.z ≤ cloud n

def spots (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) : Finset (Shifts L n) := by
  classical
  exact univ.filter fun u : Shifts L n => Hit p n (x+u.val)

theorem spot_mem {u : Shifts L n} : u ∈ spots p n x ↔ Hit p n (x+u.val) := by
  classical
  simp [spots]

theorem Layout.spots (q : Layout p) (n : ℕ) (x : Sites 2 L) :
    (Drum.spots p n x).card * (2^(2*n+10))^2 ≤ Fintype.card (Shifts L n) := by
  classical
  by_cases e : (Drum.spots p n x).Nonempty
  · obtain ⟨u,t⟩ := e
    obtain ⟨a,i,g,y⟩ := spot_mem.mp t
    have m : 64 ≤ n := g ▸ q.rank _ i
    have s : 2*outer n < L := by have b := q.size _ i;rw [g] at b;omega
    have o (b : Token 2 L) (v : Shifts L n) (l : sep (x+v.val) b.z ≤ cloud n) :
        sep x b.z ≤ 2*outer n := by
      have d := moved x v
      rw [Loop.reverse] at d
      have := cloud_small m
      exact (Loop.triangle _ (x+v.val) _).trans (by omega)
    let f (u : Shifts L n) := x+u.val
    have w : (Drum.spots p n x).image f ⊆ Loop.cube a.z (cloud n) := by
      intro z h
      obtain ⟨v,v₀,rfl⟩ := mem_image.mp h
      obtain ⟨c,j,k,d⟩ := spot_mem.mp v₀
      rw [q.unique i j g k (o a u y) (o c v d)]
      exact Loop.in_cube.mpr d
    have j := (card_le_card w).trans (Loop.cube_card ..)
    rw [card_image_of_injective _ (show Function.Injective f from
      fun _ _ h => Subtype.ext (add_left_cancel h))] at j
    rw [Fintype.card_coe,cube_size s]
    refine (Nat.mul_le_mul_right _ j).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ((cloud_bound m).trans (by omega)) _
  rw [not_nonempty_iff_eq_empty.mp e,card_empty,zero_mul];omega

end Drum
end HH
