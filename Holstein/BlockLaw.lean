module

public import Holstein.Inset

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

open Z8
variable {d l L N : ℕ} [NeZero l] [NeZero L] {S : Type}

def fill (e : l ≤ L) (z : Z8.Box d l → S) (i : Z8.Box d L) :=
  z (Function.invFun (into d e) i)

omit [NeZero L] in
theorem fill_in (e : l ≤ L) (z : Z8.Box d l → S) (i : Z8.Box d l) :
    fill e z (into d e i) = z i := by
  rw [fill,Function.leftInverse_invFun (into d e).injective i]

omit [NeZero L] in
theorem fill_info [Fintype S] (e : l ≤ L) (p : Wall.Dist (Z8.Box d l → S)) :
    info (p.push (fill e)) (block d e) = info p univ := by
  rw [info,Dist.pushed,info]
  refine p.eq fun z _ => ?_
  rw [cyl,cyl,Dist.push_prob]
  suffices (fun v => Same (block d e) (fill e z) (fill e v)) = (fun v => Same univ z v) by
    rw [this]
  funext v
  apply propext
  constructor
  · intro g j _
    simpa only [fill_in] using g (into d e j) (in_block e j)
  · intro g i h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    rw [fill_in,fill_in]
    exact g _ (mem_univ _)

end Tri
end HH
