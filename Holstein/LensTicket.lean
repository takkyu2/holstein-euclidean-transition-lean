module

public import Holstein.LensSym

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable (p : Seed d N L S v) {A : Finset (Sites d L)} {φ : Sites d L → Bool}
    {u w r : Picks S (Sites d L)} {x y z : Config d N L}

/-- A global symmetry of the weights can be localized to any union of marked components. -/
theorem exchange_ticket
    (h : marks S v u y = marks S v w x)
    (l : ∀ i, φ i = true → r i = u i ∧ z i = y i)
    (q : ∀ i, φ i ≠ true → r i = w i ∧ z i = x i)
    (g : Web.ConstantOn (grid p.hi L).stars A φ) :
    Net.ticket dust (marks S v r z) A = Net.ticket dust (marks S v w x) A := by
  unfold Net.ticket Net.partition
  refine congrArg (_ * ·) (sum_congr rfl fun C t => ?_)
  unfold Net.inflate
  refine congrArg (· / _) ?_
  let U := C.filter (fun i => φ i = true)
  let T := C.filter (fun i => ¬φ i = true)
  have cf (i) (e : i ∈ C) (j) (k : j ∈ (grid p.hi L).stars i) : φ i = φ j :=
    g i ((mem_powerset.mp t) e) _ ((grid p.hi L).center i) _ k
  have b : (grid p.hi L).apart U T := by
    refine disjoint_left.mpr fun j a b => ?_
    obtain ⟨i,e,k⟩ := (grid p.hi L).halo_mem.mp a
    obtain ⟨e,f⟩ := mem_filter.mp e
    exact (mem_filter.mp b).2 ((cf _ e _ k).symm.trans f)
  have right : marks S v r z T = marks S v w x T := by
    refine local_eq p fun j a => ?_
    obtain ⟨i,e,k⟩ := (grid p.hi L).halo_mem.mp a
    obtain ⟨e,f⟩ := mem_filter.mp e
    exact q j fun n => f ((cf _ e _ k).trans n)
  have left : marks S v r z U = marks S v u y U := by
    refine local_eq p fun j a => ?_
    obtain ⟨i,e,k⟩ := (grid p.hi L).halo_mem.mp a
    obtain ⟨e,f⟩ := mem_filter.mp e
    exact l j ((cf _ e _ k).symm.trans f)
  have j : U ∪ T = C := filter_union_filter_not_eq ..
  rw [← j,factor p r z b,factor p w x b,left,h,right]

end Lens
end HH
