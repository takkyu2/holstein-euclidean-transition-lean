module

public import Holstein.LoopCycles

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

def seam (L : ℕ) [NeZero L] (p : Fin d → M) : Chain d L M :=
  fun i x => if pos 0 i x = 0 then p i else 0

theorem seam_closed (p : Fin d → M) : C (seam L p) = 0 := by
  funext i j x
  by_cases t : i=j
  · subst i;exact congrFun ((C_closed _).zero j) x
  simp [C,D,seam,pos_other _ _ t,pos_other _ _ (Ne.symm t)]

theorem seam_period (p : Fin d → M) : period (seam L p) = p := by
  funext i
  have e : 0 < L := NeZero.pos L
  rw [period,sumLine,sum_eq_single 0]
  · rw [seam,pos_line _ _ _ e,ite_eq_left rfl]
  · intro n h y
    rw [seam,pos_line _ _ _ (mem_range.mp h),ite_eq_right y]
  simp [e]

theorem period_sub (u v : Chain d L M) : period (u-v) = period u - period v := by
  funext i; simp [period,sumLine,sum_sub_distrib]

theorem period_grad (f : Sites d L → M) : period (Gd f) = 0 := by
  funext i;rw [period,Gd,sum_D];rfl

theorem split (w : C u = C v) (z : Sites d L) :
    ∃ f : Sites d L → M, f z = 0 ∧ u = v + seam L (period (u-v)) + Gd f := by
  have j : C (u-v-seam L (period (u-v))) = 0 := by rw [C_sub,C_sub,w,sub_self,seam_closed,sub_self]
  obtain ⟨f,t⟩ := primitive j (by rw [period_sub,seam_period,sub_self])
  have h : Gd (fun x => f x - f z) = Gd f := by funext i x;exact sub_sub_sub_cancel_right _ _ _
  exact ⟨fun x => f x-f z,sub_self _,by rw [h,t];abel⟩

end Loop
end HH
