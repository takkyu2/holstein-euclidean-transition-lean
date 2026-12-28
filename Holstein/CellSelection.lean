module

public import Holstein.PhysicalCenter

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Port Macro Cell

def Selected (c H z v : ℝ) :=
  ∃ R : ℝ, ∃ p : ℝ → ℝ × ℝ,
    R ∈ Set.Ioo (1023/1024:ℝ) 1 ∧ R = tanh (c*R) ∧
    z = ((p H).1+(p H).2)/2 ∧ v = H/(Δ+1) ∧
    (∀ h ∈ Set.Icc 0 (Δ-1/32),
      (p h).1 ∈ Set.Icc (1023/1024:ℝ) 1 ∧ (p h).2 ∈ Set.Icc (-1:ℝ) (-1023/1024) ∧
      (p h).1 = tanh (c*(h-Δ*(p h).2)) ∧ (p h).2 = tanh (c*(h-Δ*(p h).1)) ∧
      1/3 < (latitude Δ h R).2 ∧
      ∀ A B, Minimizes Δ c h A B ↔
        (h ≤ H ∧ Axial (p h) A B) ∨
        (H ≤ h ∧ A = latitude Δ h R ∧ B = latitude Δ h R)) ∧
    Cell.costC Δ c p H = Cell.costS Δ c R H ∧ HasDerivAt (Cell.costC Δ c p) (-2*z) H ∧
    HasDerivAt (Cell.costS Δ c R) (-2*v) H ∧
    costs Δ c z (((p H).1-(p H).2)/2) v (latitude Δ H R).2

theorem selected (D : Junction) (hc : 1000000 ≤ D.c) :
    Selected D.c D.H (zc D.x D.y) D.s.1 := by
  obtain ⟨R,H,p,hr,o,_,_,g,l,m,n,_,_,w⟩ := unit_cell _ hc
  obtain ⟨_,_,_,_,b,r⟩ := g D.H (Set.Ioo_subset_Icc_self D.meet.field)
  have a := (D.meet.colors (pole D.x) (pole D.y)).mpr (Or.inl rfl)
  have s := (D.meet.colors D.s D.s).mpr (Or.inr (Or.inr rfl))
  have t : H ≤ D.H := by
    rcases (r _ _).mp s with ⟨_,⟨j,_⟩|⟨j,_⟩⟩|⟨i,_,_⟩
    · have f := D.meet.r_bound;rw [j] at f;norm_num [pole] at f
    · have f := D.meet.r_bound;rw [j] at f;norm_num [pole] at f
    exact i
  have e : D.H ≤ H ∧ zc D.x D.y = ((p D.H).1+(p D.H).2)/2 := by
    rcases (r _ _).mp a with ⟨i,⟨j,k⟩|⟨j,k⟩⟩|⟨_,k,_⟩
    · simp only [pole,Prod.mk.injEq] at j k
      exact ⟨i,by rw [j.1,k.1];rfl⟩
    · simp only [pole,Prod.mk.injEq] at j k
      exact ⟨i,by rw [j.1,k.1,zc,add_comm]⟩
    rw [← k] at b
    norm_num [pole] at b
  obtain rfl := t.antisymm e.1
  rw [e.2,(positions D hc).1]
  exact ⟨R,p,hr,o,rfl,rfl,g,l,m,n,w⟩

end Z8
end HH
