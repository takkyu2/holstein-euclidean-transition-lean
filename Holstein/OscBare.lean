module

public import Holstein.OscCharge

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

def bareB (K : ℕ) := ladder K - diagonal charge

theorem shifted_b (s : Bool) (i j : ℕ) :
    HasSum (fun n => shift s i n * (√(↑(n+1):ℝ) * shift s j (n+1)))
      ((if i+1 = j then √(j:ℝ) else 0) - (if i = j then -sign s else 0)) := by
  have p := ((shift_orth s i j).mul_left (sign s)).add
    ((shift_orth s i (j-1)).mul_left (√(j:ℝ)))
  convert p using 1
  · funext n
    rw [HH.lower]
    ring
  have z : (√(j:ℝ)) * (if i = j-1 then 1 else 0) =
      if i+1 = j then √(j:ℝ) else 0 := by
    cases j <;> simp
  rw [z]
  split_ifs <;> ring

theorem bare_coeff {K : ℕ} (x y : Ion K) :
    HasSum (fun n : ℕ => if x.1 = y.1 then numberWave x n * (√(↑(n+1):ℝ) *
      numberWave y (n+1)) else 0) (bareB K x y) := by
  by_cases a : x.1 = y.1
  · rcases x with ⟨⟨r,s⟩,i⟩
    rcases y with ⟨u,j⟩
    change (r,s) = u at a
    subst u
    cases r
    · simpa [numberWave,bareB,ladder,charge,diagonal_apply,Fin.val_inj] using
        shifted_b s i.val j.val
    · simp only [ite_true,numberWave,bareB,ladder,Matrix.sub_apply,Matrix.of_apply,
        diagonal_apply,charge,ite_self,sub_zero,true_and]
      convert hasSum_single (f:=fun n : ℕ => (if n = i.val then (1:ℝ) else 0) *
        (√(↑(n+1):ℝ) * (if n+1=j.val then 1 else 0))) i.val (by
          intro b h
          simp [h]) using 1
      by_cases h : i.val+1=j.val
      · simp [h]
      simp [h]
  have h : x ≠ y := fun e => a (e ▸ rfl)
  simp [a,h,bareB,ladder]

end Osc
end HH
