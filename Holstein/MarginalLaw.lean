module

public import Holstein.LawBasic

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]

variable (p : Dist (V → S)) {A B : Finset V} {x y : V → S}

open scoped Classical

def Same (A : Finset V) (x y : V → S) := ∀ i ∈ A, x i = y i
def cyl (p : Dist (V → S)) (A : Finset V) (x : V → S) := p.prob (Same A x)
def info (p : Dist (V → S)) (A : Finset V) := p.avg fun x => -log (cyl p A x)

omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem Same.refl (A : Finset V) (x : V → S) : Same A x x := fun _ _ => rfl
omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem Same.symm (h : Same A x y) : Same A y x := fun i hi => (h i hi).symm
omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem Same.trans {z : V → S} (h : Same A x y) (k : Same A y z) :
    Same A x z := fun i hi => (h i hi).trans (k i hi)
omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem Same.shrink (h : Same A x y) (s : B ⊆ A) : Same B x y := fun i hi => h i (s hi)

theorem cyl_congr (h : Same A x y) : cyl p A x = cyl p A y := by
  have k : Same A x = Same A y := funext fun _ =>
    propext ⟨fun g => h.symm.trans g,fun g => h.trans g⟩
  rw [cyl,cyl,k]

theorem cyl_nn (A : Finset V) (x : V → S) : 0 ≤ cyl p A x := p.prob_nn _
theorem cyl_pos (A : Finset V) (h : 0 < p.w x) : 0 < cyl p A x :=
  h.trans_le (p.atom_le _ (Same.refl A x))

theorem cyl_empty (x : V → S) : cyl p ∅ x = 1 := by
  simp [cyl,Dist.prob,Same,p.const]

theorem info_empty : info p ∅ = 0 := by simp [info,cyl_empty,p.const]

theorem cyl_full (x : V → S) : cyl p univ x = p.w x := by
  have h (y) : Same univ x y ↔ y = x :=
    ⟨fun g => funext fun i => (g i (mem_univ _)).symm,by rintro rfl;exact Same.refl _ _⟩
  simp [cyl,Dist.prob_formula,h]

theorem condition (A : Finset V) (f : (V → S) → ℝ) :
    p.avg (fun x => p.avg (fun y => if Same A x y then f y else 0) / cyl p A x) =
      p.avg f := by
  let F := fun x y => (if Same A x y then f y else 0) / cyl p A x
  have g (x) : p.avg (fun y => if Same A x y then f y else 0) / cyl p A x =
      p.avg (F x) := by simp only [Dist.avg,sum_div,F,mul_div_assoc]
  simp_rw [g]
  rw [p.move p F]
  apply p.eq
  intro y hy
  have h (x) : F x y = (if Same A y x then 1 else 0) * (f y / cyl p A y) := by
    by_cases u : Same A x y
    · simp [F,u,u.symm,cyl_congr p u]
    · simp [F,u,show ¬ Same A y x from fun k => u k.symm]
  simp_rw [h]
  simp only [Dist.avg,← mul_assoc,← sum_mul]
  exact mul_div_cancel₀ (f y) (cyl_pos p A hy).ne'

end Wall
end HH
