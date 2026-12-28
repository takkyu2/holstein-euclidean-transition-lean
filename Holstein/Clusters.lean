module

public import Holstein.PartGas

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net


def choices (A : Finset V) (i : V) :=
  (G.clan i A).sigma fun C => (A \ G.halo C).powerset

def joined (z : (_ : Finset V) × Finset V) := z.1 ∪ z.2

theorem selected {t} (e : t ∈ G.choices A i) :
    t.1 ∈ G.clan i (joined t) ∧ G.apart t.1 t.2 ∧ G.apart t.1 (joined t \ t.1) ∧
    joined t ∈ A.powerset.filter (i ∈ ·) ∧ joined t \ t.1 = t.2 := by
  obtain ⟨h,g⟩ := mem_sigma.mp e
  obtain ⟨u,v,s⟩ := G.mem_clan.mp h
  have w := mem_powerset.mp g
  have a : G.apart t.1 t.2 :=
    disjoint_left.mpr fun _ z b => (mem_sdiff.mp (w b)).2 z
  have b := Disjoint.mono_left (G.extend _) a
  have r : joined t \ t.1 = t.2 := by
    ext j; simp only [joined,Finset.mem_sdiff,mem_union];exact ⟨fun e' => e'.1.resolve_left e'.2,
      fun h' => ⟨.inr h',disjoint_right.mp b h'⟩⟩
  exact ⟨G.mem_clan.mpr ⟨u,v,subset_union_left⟩,a,by rwa [r],mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset s (w.trans sdiff_subset)),mem_union_left _ u⟩,r⟩

theorem sum_parts (i : V) (A : Finset V) (f : Finset V → ℝ) :
    (∑ t ∈ G.choices A i, f (joined t)) = ∑ D ∈ A.powerset with i ∈ D, f D := by
  refine sum_bij (fun t _ => joined t) (fun t h => (G.selected h).2.2.2.1) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨B,b⟩ h ⟨C,c⟩ k e
    obtain ⟨a,-,d,-,m⟩ := G.selected h
    obtain ⟨z,-,g,-,n⟩ := G.selected k
    obtain ⟨u,v,s⟩ := G.mem_clan.mp a
    obtain ⟨j,w,l⟩ := G.mem_clan.mp z
    rw [e] at s d m
    have r : B = C := Subset.antisymm (G.largest g v j u s) (G.largest d w u j l)
    subst C
    have p : b = c := m.symm.trans n
    rw [p]
  · intro D h
    obtain ⟨k,b⟩ := mem_filter.mp h
    obtain ⟨C,l,w⟩ := G.part b
    obtain ⟨t,g,s⟩ := G.mem_clan.mp l
    refine ⟨⟨C,D \ C⟩,mem_sigma.mpr ⟨G.mem_clan.mpr ⟨t,g,s.trans (mem_powerset.mp k)⟩,
      mem_powerset.mpr fun j v => ?_⟩,union_sdiff_of_subset s⟩
    exact mem_sdiff.mpr ⟨mem_powerset.mp k (mem_sdiff.mp v).1,disjoint_right.mp w v⟩

end Net

end Gas
end HH
