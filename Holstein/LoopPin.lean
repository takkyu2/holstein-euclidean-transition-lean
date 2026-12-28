module

public import Holstein.LoopSeam

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

theorem Gd_sub (f g : Sites d L → M) : Gd (f-g) = Gd f - Gd g := funext fun i => D_sub i f g

theorem pin (h : Gd f = Gd g) (t : f x = g x) : f = g := by
  have e : Gd (f-g) = 0 := by rw [Gd_sub,h,sub_self]
  funext y
  have p := stand (f:=f-g) (fun i => congrFun e i) y x
  rwa [Pi.sub_apply,Pi.sub_apply,t,sub_self,sub_eq_zero] at p

theorem period_add (u v : Chain d L M) : period (u+v) = period u + period v := by
  exact sub_eq_iff_eq_add.mp (show period (u+v)-period v = period u by
    rw [← period_sub,add_sub_cancel_right])

theorem C_add (u v : Chain d L M) : C (u+v) = C u+C v :=
  sub_eq_iff_eq_add.mp (by rw [← C_sub,add_sub_cancel_right])

theorem unique {p t : Fin d → M} (e : seam L p + Gd f = seam L t + Gd g)
    (h : f x = g x) : p = t ∧ f = g := by
  have j := congrArg period e
  rw [period_add,period_add,seam_period,seam_period,period_grad,period_grad,add_zero,add_zero] at j
  rw [j] at e
  exact ⟨j,pin (add_left_cancel e) h⟩

def steady (L : ℕ) (p : Fin d → ℝ) : Chain d L ℝ := fun i _ => p i / L

theorem steady_flat (p : Fin d → ℝ) : C (steady L p) = 0 := by
  funext i j x;simp [C,D,steady]

theorem steady_period (p : Fin d → ℝ) : period (steady L p) = p := by
  funext i; simp [period,sumLine,steady];exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))

theorem seam_to_steady (p : Fin d → ℝ) : ∃ f : Sites d L → ℝ, seam L p = steady L p + Gd f := by
  obtain ⟨f,h⟩ := primitive (show C (seam L p-steady L p) = 0 by
    rw [C_sub,seam_closed,steady_flat,sub_self]) (by rw [period_sub,seam_period,steady_period,sub_self])
  exact ⟨f,by rw [h];abel⟩

end Loop
end HH
