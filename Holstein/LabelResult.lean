module

public import Holstein.OrderedMean

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {m k : ℕ}

theorem mean_insertion (m : ℕ) (h : ℝ) (z : Visit Unit) :
    univ.expect (row m h z) = kernel (completeCell (Fin m) h) z.dt *
      univ.expect (fun i : Fin m =>
        spinUnit (z.x.1,i) (z.y.1,i) z.s z.r z.u z.v) := by
  rw [mul_expect];rfl

theorem mean_touched (h b : ℝ) (B : Fin m → TestOp m) (z : Fin k → Visit Unit) :
    univ.expect (touched h b B z) = blended h b (univ.expect B) z := by
  let e := Equiv.piOptionEquivProd (α:=Fin k) (β:=fun _ => Fin m)
  let v := touched h b B z
  rw [← Fintype.expect_equiv e.symm (fun p => v (e.symm p)) v (fun _ => rfl),
    ← univ_product_univ,expect_product]
  change univ.expect (fun i => univ.expect (response h b (B i) z)) = _
  simp_rw [average_formula]
  unfold blended
  rw [avg_complex,← expect_div,← mul_expect,trace_mean,← expect_mul,← mul_expect]

theorem unpinned [NeZero m] (h : ℝ) {b : ℝ} (hb : 0 ≤ b) {B : TestOp m}
    (g : central B) (a : Bnd B 1) {z : Fin k → Visit Unit} (s : ∀ j, (z j).valid) :
    univ.expect (fun x => ‖response h b B z x - blended h b B z‖^2) ≤
      8*Mark.collision k m := by
  rw [← average_formula]
  exact estimates h hb g a s

theorem pinned [NeZero m] (h : ℝ) {b : ℝ} (hb : 0 ≤ b) {z : Fin k → Visit Unit}
    (v : ∀ j, (z j).valid) (c : Bool) (i : Fin m) :
    univ.expect (fun x => ‖response h b (source (pairFull (c,i))) z x -
      blended h b (univ.expect (fun j : Fin m => source (pairFull (c,j)))) z‖^2) ≤
      8*Mark.collision (k+1) m := by
  rw [← mean_touched]
  exact physical_pin h hb v c i

theorem center_one : central (1:TestOp m) := fun _ => Cov.one _

theorem uniform_labels (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ h b : ℝ, 0 ≤ b → ∀ z : Fin k → Visit Unit, (∀ j, (z j).valid) →
      (∀ B : TestOp m, central B → Bnd B 1 →
        univ.expect (fun x => ‖response h b B z x - blended h b B z‖^2) < ε) ∧
      (∀ c : Bool, ∀ i : Fin m, univ.expect (fun x =>
        ‖response h b (source (pairFull (c,i))) z x -
          blended h b (univ.expect (fun j : Fin m => source (pairFull (c,j)))) z‖^2) < ε) := by
  filter_upwards [eventually_gt_atTop 0,(Mark.collision_limit k 1).eventually_lt_const he,
    (Mark.collision_limit (k+1) 1).eventually_lt_const he] with m hm p q h b hb z v
  let : NeZero m := ⟨hm.ne'⟩
  simp only [one_pow,mul_one] at p q
  exact ⟨fun _ g a => (unpinned h hb g a v).trans_lt p,
    fun c i => (pinned h hb v c i).trans_lt q⟩

end EndTrace
end HH
