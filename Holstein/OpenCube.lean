module

public import Holstein.Euclidean

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {d L : ℕ} [NeZero L] {S : Type}

variable (M : Model (Z8.Box d L) S) {δ K R η κ w : ℝ} {r : Equiv.Perm S}


theorem axis_solid (u : M.dirs = axes d L) : M.Solid (openBox d L) := by
  intro g k
  have p (x : Z8.Box d L) (a : x ∉ openBox d L) : g x = g 0 := by
    simp only [openBox,mem_filter,mem_univ,true_and,not_forall,ne_eq,not_not] at a
    obtain ⟨i,h⟩ := a
    let f := fun x : Z8.Box d L => Function.update x i 0
    have outside (v) : ¬ M.freeSite (openBox d L) (f v) :=
      fun e => (mem_filter.mp e.1).2 i (by simp [f])
    suffices r : ∀ v, g (f v) = g 0 by
      simpa [f,← h] using r x
    apply M.axis_span u
    · simp [f]
    intro v t ht b
    have r := ht
    rw [u,axes] at r
    obtain ⟨j,_,rfl⟩ := mem_image.mp r
    by_cases e : i = j
    · subst j
      refine (congrArg g ?_).trans b
      funext a
      by_cases w : a = i
      · subst a; simp [f]
      · simp [f,Function.update_of_ne w,Z8.delta,Pi.single_eq_of_ne w]
    have p : f (v+Z8.delta j true) = f v+Z8.delta j true := by
      funext a
      by_cases w : a = i
      · subst a; simp [f,Z8.delta,Pi.single_eq_of_ne e]
      · simp [f,Function.update_of_ne w]
    rw [p]
    have c := outside (v+Z8.delta j true)
    rw [p] at c
    exact (k (f v,Z8.delta j true) (mem_product.mpr ⟨mem_univ _,ht⟩)
      (outside v) c).symm.trans b
  have h (v) (j : ¬M.freeSite (openBox d L) v) : g v = g 0 := by
    by_cases r : v ∈ openBox d L
    · obtain ⟨-,e,a,b⟩ := not_not.mp fun t => j ⟨r,t⟩
      obtain ⟨s,t⟩ := mem_filter.mp a
      rcases b with rfl|rfl
      · have l : dst e ∉ openBox d L := fun w => t (iff_of_true r w)
        exact (k e s j (fun z => l z.1)).trans (p _ l)
      · have l : e.1 ∉ openBox d L := fun w => t (iff_of_true w r)
        exact (k e s (fun z => l z.1) j).symm.trans (p _ l)
    · exact p _ r
  exact fun x y a b => (h x a).trans (h y b).symm

theorem cube_peierls [Fintype S] (u : M.dirs = axes d L) (m : 2 ≤ d) (v : d ≤ 3)
    (h : M.Control K R η r) (w' : M.Balanced δ w) (s : M.Strong K R δ η κ)
    (g : 12000 ≤ κ) (l : exp (-(κ/2)) ≤ δ) : M.Limited (openBox d L) δ :=
  M.peierls (M.axis_span u) ((M.axis_count u).trans v) h w' s g l _
    ⟨M.axis_solid u,M.axis_thin u m,M.axis_lane u m⟩

end Model

end Wall
end HH
