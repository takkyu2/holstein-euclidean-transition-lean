module

public import Holstein.PhysicalStep

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro

theorem pole_decay {c H x y : ℝ} (a : 0 < c) (b : H < Δ-1/32)
    (l : x ∈ Set.Icc (1023/1024:ℝ) 1) (e : y = tanh (c*(H-Δ*x))) :
    zc x y ≤ exp (-(c/32)) := by
  have h : Δ * x - H ≥ 1/64 := by
    have i : Δ ≤ 8 := Cell.delta_mem.2
    have j : 0 ≤ Δ := (exp_pos _).le
    linarith only [i,b,mul_le_mul_of_nonneg_left l.1 j]
  have q := Cell.hyp_lower (-(c*(H-Δ*x)))
  rw [tanh_neg,← e] at q
  have v : exp (-(2 * -(c*(H-Δ*x)))) ≤ exp (-(c/32)) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h a.le]
  unfold zc
  linarith only [q,v,l.2]

theorem positions (D : Junction) (h : 1000000 ≤ D.c) :
    D.s.1 = D.H/(Δ+1) ∧ zc D.x D.y ≤ exp (-(D.c/32)) := by
  obtain ⟨R,H,p,_,_,_,_,c,_⟩ := Cell.unit_cell D.c h
  obtain ⟨x,_,_,e,b,m⟩ := c D.H (Set.Ioo_subset_Icc_self D.meet.field)
  have a := (D.meet.colors (Cell.pole D.x) (Cell.pole D.y)).mpr (Or.inl rfl)
  have s := (D.meet.colors D.s D.s).mpr (Or.inr (Or.inr rfl))
  constructor
  · rcases (m _ _).mp s with ⟨_,⟨j,_⟩|⟨j,_⟩⟩|⟨_,k,_⟩
    · have f := D.meet.r_bound;rw [j] at f;norm_num [Cell.pole] at f
    · have f := D.meet.r_bound;rw [j] at f;norm_num [Cell.pole] at f
    exact congrArg Prod.fst k
  have d := pole_decay D.meet.cpos D.meet.field.2 x e
  rcases (m _ _).mp a with ⟨_,⟨j,k⟩|⟨j,k⟩⟩|⟨_,k,_⟩
  · simp only [Cell.pole,Prod.mk.injEq] at j k
    rw [j.1,k.1];exact d
  · simp only [Cell.pole,Prod.mk.injEq] at j k
    rw [j.1,k.1,zc,add_comm];exact d
  rw [← k] at b
  norm_num [Cell.pole] at b

end Z8
end HH
