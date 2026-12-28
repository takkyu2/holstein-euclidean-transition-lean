module

public import Holstein.NeedleSupport
public import Holstein.NeedleRewind
public import Holstein.ReverseCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

open Period Tri Wall Web
variable {d N L : ℕ} [NeZero L] (S : Trial ρ₀) {w : ℝ} (v : ℝ) {b : d ≤ 3}
    {A : Finset (Sites d L)} {x y : Config d N L} {q r : Roads d L → ℂ}
    {φ : Sites d L → Bool}


theorem like (g : ∀ i ∈ A, ∀ j ∈ (grid b L).stars i, x j = y j)
    (e : ∀ i, (streets d L i).1 ∈ A → q i = r i) :
    marks S x v q A = marks S y v r A := by
  refine local_share _ _ _ _ _ ?_ e
  intro j h
  have a (i) (k : i ∈ (grid b L).halo A) : x i = y i := by
    obtain ⟨l,p,c⟩ := (grid b L).halo_mem.mp k
    exact g l p i c
  exact ⟨congrArg (styleU S.D v) (a _ (both_near b h).1),
    congrArg (styleU S.D v) (a _ (both_near b h).2)⟩

theorem invert_marks
    (g : Web.ConstantOn (grid b L).stars (troubled w x ∪ A) φ)
    (e : ∀ i, (streets d L i).1 ∈ A →
      r i = if φ (streets d L i).1 then -q i else q i) :
    marks S (invert φ x) v r A = marks S x v q A := by
  let U := A.filter (fun i => φ i = true)
  let T := A.filter (fun i => ¬φ i = true)
  have a (i) (y : i ∈ A) (j) (k : j ∈ (grid b L).stars i) : φ i = φ j :=
    g i (mem_union_right _ y) _ ((grid b L).center i) _ k
  have t : (grid b L).apart U T := by
    refine disjoint_left.mpr fun j l p => ?_
    obtain ⟨i,u,k⟩ := (grid b L).halo_mem.mp l
    obtain ⟨y,m⟩ := mem_filter.mp u
    exact (mem_filter.mp p).2 ((a _ y _ k).symm.trans m)
  have y : marks S (invert φ x) v r T = marks S x v q T := by
    refine like S v (b:=b) ?_ ?_
    · intro i h j k
      obtain ⟨m,n⟩ := mem_filter.mp h
      exact ite_eq_right fun z => n ((a _ m _ k).trans z)
    intro i h
    exact (e i (mem_filter.mp h).1).trans (ite_eq_right (mem_filter.mp h).2)
  have u : marks S (invert φ x) v r U = marks S (rewind ∘ x) v (-q) U := by
    refine like S v (b:=b) ?_ ?_
    · intro i h j k
      obtain ⟨m,n⟩ := mem_filter.mp h
      exact ite_eq_left ((a _ m _ k).symm.trans n)
    intro i h
    exact (e i (mem_filter.mp h).1).trans (ite_eq_left (mem_filter.mp h).2)
  have f : U ∪ T = A := filter_union_filter_not_eq ..
  have z : marks S (rewind ∘ x) v (-q) U = marks S x v q U := share_rev _ _ _ _ _ _
  rw [← f]
  simp only [marks,parts _ _ _ _ _ (isolated b t)]
  exact congrArg₂ (·*·) (u.trans z) y

end Needle
end HH
