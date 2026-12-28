module

public import Holstein.AtlasEdge

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


theorem refine_pure (b : 1000000 ≤ D.c) (p : k ∈ area)
    (l : if a then D.H < k else k < D.H) :
    ∃ x y : ℝ, ∃ s : Cell.Spin,
      Single a D.c k x y s ∧ wc x y ≤ 1 ∧ s.2 ≤ 1 ∧ Solo.Pure D.c k x y s a := by
  obtain ⟨X,Y,t,i,j,g⟩ := Solo.pure_strict D.meet b p l
  cases a
  · refine ⟨X,Y,(zc X Y+1,1),⟨D.positive,room p,i,by norm_num,?_⟩,
      poles g,le_rfl,fun A B h => g A B h⟩
    simp [jump]
  refine ⟨-1,-3,t,⟨D.positive,room p,by norm_num [wc],j,?_⟩,
    by norm_num [wc],latitude g,fun A B h => g A B h⟩
  obtain ⟨A,B,q⟩ := Cell.exists_minimum Δ D.c k
  have f : (A,B) = plane t := g A B q
  have m := q.1.2
  rw [show A = t from congrArg Prod.fst f] at m
  unfold jump zc
  nlinarith [sq_nonneg t.2]

theorem beyond (b : 1000000 ≤ D.c) (p : k ∈ area)
    (l : if a then D.H < k else k < D.H) (g : Tendsto h atTop (𝓝 k)) :
    ∃ R : Book (some a), R.c = D.c ∧ Fits R ∧ R.h = h := by
  obtain ⟨X,Y,t,j,u,v,w⟩ := refine_pure b p l
  have e : Pinned a D.c k X Y t h :=
    ⟨g,fun _ r s i => Solo.pure_word w b p g r s i⟩
  exact ⟨⟨D.c,k,X,Y,t,1,h,j,e,one_pos⟩,rfl,⟨u,v⟩,rfl⟩

def remote (D : Junction) (a : Bool) (ℓ : ℕ → ℝ) := far D.h ℓ D.c D.x D.y D.s a

theorem adjacent (D : Junction) (a : Bool) (g : Tendsto ℓ atTop atTop)
    (f : Tendsto (remote D a ℓ) atTop (𝓝 D.H)) :
    ∃ R : Book (some a), R.c = D.c ∧ Fits R ∧ R.h = remote D a ℓ := by
  have j : Single a D.c D.H D.x D.y D.s :=
    ⟨D.positive,room (Set.Ioo_subset_Icc_self D.meet.field),D.meet.gap,D.latitude,D.slope⟩
  have e : Pinned a D.c D.H D.x D.y D.s (remote D a ℓ) :=
    ⟨f,fun _ r s i => static_far D.meet D.center D.pos a g f r s i⟩
  exact ⟨⟨D.c,D.H,D.x,D.y,D.s,1,_,j,e,one_pos⟩,rfl,fits D,rfl⟩

end Atlas
end HH
