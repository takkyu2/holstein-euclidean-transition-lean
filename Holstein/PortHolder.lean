module

public import Holstein.PortMove

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter} {c h R : ℝ}
    {M : Op (Spins (Fin m))} {x : Fin k → Fin m}


theorem raw_unit [NeZero m] (p : 0 < c) (g : Bnd M 1)
    (j : Mesh.legal (List.ofFn t)) (h : ℝ) (v : Fin k → Letter) (x : Fin k → Fin m) :
    |raw c h M t v x| ≤ 1 := by
  let β := spinBeta (Fin m) c
  let w := List.ofFn fun i => (β * t i,unit (v i) (x i))
  have b : 0 ≤ β := div_nonneg p.le (mul_pos (size_pos _) J_pos).le
  have d : ∀ y ∈ w, 0 ≤ y.1 ∧ Bnd y.2 1 := by
    intro y u
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    exact ⟨mul_nonneg b (j.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).le,(unitM_bound ..).loc' _⟩
  have a : β * idle t + (w.map Prod.fst).sum = β := by
    simp only [w,idle,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,← Finset.mul_sum]
    ring
  have y : (cell (Fin m) h)ᵀ = cell (Fin m) h := spin_sym ..
  have r := real_holder y (complete y) M (β*idle t) (mul_nonneg b (sub_nonneg.mpr j.1)) g w d
  rw [a,realWord] at r
  simp only [w,List.map_ofFn] at r
  rw [raw,abs_div,abs_of_pos (part_pos ..),div_le_iff₀ (part_pos ..),one_mul]
  exact r

theorem raw_bound [NeZero m] (p : 0 < c) {C : ℝ} (a : 0 < C) (g : Bnd M C)
    (j : Mesh.legal (List.ofFn t)) (h : ℝ) (v : Fin k → Letter) (x : Fin k → Fin m) :
    |raw c h M t v x| ≤ C := by
  have i := raw_unit p (qualify_scaled a g) j h v x
  rw [raw,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,mul_div_assoc,abs_mul,
    abs_of_pos (inv_pos.mpr a),inv_mul_le_iff₀ a,mul_one] at i
  exact i

def component (m : ℕ) (G : Cell.Spin → ℝ) (w R : ℝ) (a : Color) (n : ℤ) :=
  readOp (Fin m) G * Phase.axialTerm (Fin m) w R a n

theorem component_bound [NeZero m] {G : Cell.Spin → ℝ} (e : Masked G) (p : 0 < c)
    (w : ℝ) (b : 1/3 < R) (a : Color) (j : Mesh.legal (List.ofFn t)) (h : ℝ) (v : Fin k → Letter)
    (x : Fin k → Fin m) :
    |raw c h (component m G w R a (-Moment.total (List.ofFn v))) t v x| ≤ 6^k := by
  have i := (masked_bnd (Fin m) e).mul (axial_bound (Fin m) w b a (-Moment.total (List.ofFn v)))
  rw [one_mul,Int.natAbs_neg] at i
  exact (raw_bound p (by positivity) i j h v x).trans
    (pow_le_pow_right₀ (by norm_num) (by simpa only [List.length_ofFn] using total_size (List.ofFn v)))

end Port
end HH
