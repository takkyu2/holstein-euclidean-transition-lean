module

public import Holstein.Wires
public import Holstein.Corrector
public import Holstein.SharedMark

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

open Matrix Flow Z8

variable {d L m K : ℕ} {x y : Z8.Box d L} {s s' : Bool} {i j : Fin m}

def lane (x y : Z8.Box d L) (s : Bool) (j : Fin m) : Edge (Index d m L) :=
  if s then ((y,j),(x,j)) else ((x,j),(y,j))

theorem lane_shared (x y : Z8.Box d L) (s : Bool) (j : Fin m) :
    (lane x y s j).1.2 = j ∧ (lane x y s j).2.2 = j := by cases s <;> simp [lane]

theorem lane_inj (h : x ≠ y) (e : lane x y s i = lane x y s' j) : s = s' ∧ i = j := by
  cases s <;> cases s' <;> simp_all [lane]

theorem lane_edge [NeZero m] [NeZero L] (x : Z8.Box d L) (a : Fin d) (b s : Bool) (i : Fin m) :
    wire d m L (lane x (x + delta a b) s i) = 1 := by
  have r : wire d m L ((x,i),(x+delta a b,i)) = 1 := by
    rw [wire_one]
    exact ⟨.inr (a,b),by simp [offset]⟩
  cases s
  · exact r
  · exact (symmetry _ _).trans r

theorem all_external [NeZero m] [NeZero L] (d' : x ≠ y)
    (g : wire d m L ((x,i),(y,j)) = 1) :
    i = j ∧ ∃ a : Fin d, ∃ b : Bool, y = x + delta a b := by
  obtain ⟨u,h⟩ := (wire_one _ _).mp g
  rcases u with k|⟨a,b⟩ <;> simp [offset] at h
  · exact (d' h.1).elim
  · exact ⟨h.2,a,b,h.1.symm⟩

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B : Op (Duo K)} {e f : Edge I}

theorem projected_cross (h : e ≠ f) (b : OddHop B)
    (u : Basis I K → ℝ) (σ τ : Spins I) :
    (JW e A * diagonal u * JW f B) (atomGround K σ) (atomGround K τ) = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  rw [mul_diagonal]
  by_contra r
  have p := JW_ne (left_ne_zero_of_mul (left_ne_zero_of_mul r))
  have q := JW_ne (right_ne_zero_of_mul r)
  obtain ⟨g',k'⟩ := b q.2
  have same (w : Site I) (hw : Off w e) : z w = atomGround K σ w :=
    (congrFun p.1 w).symm.trans (put_off hw _ _)
  by_cases l : f.1 = e.1
  · have n : f.2 ≠ e.2 := fun r => h (Prod.ext l.symm r.symm)
    have t : (view f z).2 = (view f (atomGround K σ)).2 :=
      same _ ⟨rl _ _,fun t => n (congrArg (fun i : Site I => i.2) t)⟩
    rw [t] at k'
    norm_num [view,par,atomGround,vac,sign] at k'
  · have t : (view f z).1 = (view f (atomGround K σ)).1 :=
      same _ ⟨fun t => l (congrArg (fun i : Site I => i.2) t),lr _ _⟩
    rw [t] at g'
    norm_num [view,par,atomGround,vac,sign] at g'

theorem ordinary (d' : x ≠ y) (d'' : s ≠ s' ∨ i ≠ j)
    (u : Basis (Index d m L) K → ℝ) (σ τ : Spins (Index d m L)) :
    (JW (lane x y s i) (hop K) * diagonal u * JW (lane x y s' j) (hop K))
      (atomGround K σ) (atomGround K τ) = 0 := by
  refine projected_cross (fun e => ?_) (hop_odd K) u σ τ
  obtain ⟨p,q⟩ := lane_inj d' e
  exact d''.elim (fun t => t p) (fun t => t q)

end Mark
end HH
