module

public import Holstein.CodeCount

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical

variable {r : Equiv.Perm S} {κ : ℝ} {y : V → S} {J : V} {k : ℕ}

open Phase

def Spotted (D : Finset V) (a : Color) (y : V → S) (i : V)
    (k : ℕ) (T : Finset (Stamp V)) (x : V → S) :=
  ∃ f o labels, M.Encloses D i f o ∧ (M.seam f).card = k ∧ M.code f labels = T ∧
    M.pattern D a y f labels x

def Counted (D : Finset V) (a : Color) (y : V → S) (i t : V) (k : ℕ) (x : V → S) :=
  ∃ T ∈ M.catalog i t k, M.Spotted D a y i k T x

def Previous (D : Finset V) (δ : ℝ) :=
  ∀ A : Finset V, A.card < D.card → M.Good A → M.Limited A δ

theorem spot_bound (s : M.Spans) (d : M.Good D)
    (h : M.Control K R η r) (w' : M.Balanced δ w) (s' : M.Strong K R δ η κ)
    (g : 0 ≤ δ) (p : M.Previous D δ) {i : V} (j : i ∈ D)
    (a : Color) (y : V → S) (k : ℕ) (T : Finset (Stamp V)) :
    normZ (M.energy univ) (M.Spotted D a y i k T) ≤
      exp (-(k:ℝ)*κ) * normZ (M.energy univ) (M.Pinned D a y) := by
  by_cases e : ∃ x, M.Spotted D a y i k T x
  · obtain ⟨x,f,o,l,b,t,v,_⟩ := e
    have u (z : V → S) (l' : M.Spotted D a y i k T z) : M.pattern D a y f l z := by
      obtain ⟨f',o',l'',_,_,v',j'⟩ := l'
      refine ⟨j'.1,(M.recorded f l z).mp ?_⟩
      rw [v,← v',M.recorded]
      exact j'.2
    refine (normZ_le _ u).trans ?_
    rw [← t]
    exact M.pattern_prob h w' s' g b.2.2.1
      (fun _ u => p _ (M.subregion b s d j u).2 (M.subregion b s d j u).1) a y l
  · rw [normZ_zero _ e]
    exact mul_nonneg (exp_pos _).le (normZ_nn ..)

omit [Fintype S] in
theorem found (s : M.Spans) (d : M.Solid D) (b : M.Thin D)
    {i t r : V} (z : M.Lane D t r) (j : i ∈ D)
    {x : V → S} (u : M.Pinned D a y x) (h : M.col (x i) ≠ a) :
    ∃ k ∈ Icc 1 M.links.card, M.Counted D a y i t k x := by
  obtain ⟨n,q⟩ := z.2.2.1 i
  obtain ⟨f,o,l,v,w⟩ := M.surround s b d u j q h
  exact ⟨(M.seam f).card,mem_Icc.mpr ⟨card_pos.mpr v.2.2.2,card_filter_le ..⟩,
    M.code f l,M.indexed v z l,f,o,l,v,rfl,rfl,u,w⟩

end Model

end Wall
end HH
