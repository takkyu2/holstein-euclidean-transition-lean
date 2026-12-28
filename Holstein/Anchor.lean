module

public import Holstein.RayExit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {B E : Finset (V × V)} {i j : V} {e e' : V × V}
open scoped Classical

variable {f : V → V} {o t r : V}

theorem anchor (h : M.Encloses D i f o) (z : M.Lane D t r) :
    ∃ n : ℕ, n < (M.seam f).card ∧ (i+n • t,t) ∈ M.seam f := by
  obtain ⟨n,g,b,l⟩ := M.first_crossing z.1 i h.2.1 h.2.2.1 (z.2.2.1 i)
  have a (j : Fin (n+1)) : ∃ k : ℕ, (i+j.val • t + k • r,r) ∈ M.seam f := by
    obtain ⟨k,u,_⟩ := M.first_crossing z.2.1 _ (l j.val (Nat.le_of_lt_succ j.isLt))
      h.2.2.1 (z.2.2.2.1 _)
    exact ⟨k,u⟩
  choose k m using a
  have p : ∀ j ≤ n, f (i+j • t) ≠ f (i+(n+1) • t) := by rw [b]; exact l
  let v : Fin (n+1) → ↥(M.seam f) := fun j => ⟨_,m j⟩
  have u : Function.Injective v := by
    intro j y e
    have d : i+j.val • t = i+y.val • t :=
      z.2.2.2.2 i _ _ (k j) (k y) (congrArg (fun x : ↥(M.seam f) => x.val.1) e)
    apply Fin.ext
    exact le_antisymm
      (le_of_not_gt fun t => no_repeat p t (Nat.le_of_lt_succ j.isLt) d.symm)
      (le_of_not_gt fun t => no_repeat p t (Nat.le_of_lt_succ y.isLt) d)
  have w := Fintype.card_le_of_injective _ u
  rw [Fintype.card_fin,Fintype.card_coe] at w
  exact ⟨n,w,g⟩

theorem subregion (h : M.Encloses D i f o) (s : M.Spans)
    (g : M.Good D) (l : i ∈ D) {b : V} (w : b ≠ o) :
    M.Good (patch f b) ∧ (patch f b).card < D.card := by
  obtain ⟨_,thin,t,r,z⟩ := g
  have a (x) (c : x ∈ patch f b) : M.freeSite D x :=
    h.2.2.1 _ (fun q => w (((mem_patch ..).mp c).symm.trans q))
  have u : patch f b ⊆ D := fun x p => (a x p).1
  obtain ⟨n,v⟩ := z.2.2.1 i
  obtain ⟨j,p,q⟩ := M.some_pin s l v
  exact ⟨⟨M.solid_component s h.1 h.2.2.2 _,M.thinner thin u,t,r,M.shorten z u⟩,
    card_lt_card ⟨u,fun e => q (a j (e p))⟩⟩

end Model

end Wall
end HH
