module

public import Holstein.OddIntervals

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat

def complexify {I : Type} (A : Op I) : COp I := A.map Complex.ofReal

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Op I}

omit [DecidableEq I] in
theorem cMul (A B : Op I) : complexify (A*B) = complexify A * complexify B := by
  ext i j
  simp [complexify,Matrix.mul_apply]

omit [Fintype I] in
theorem cIdentity : complexify (1:Op I) = 1 := by
  ext i j
  simp only [complexify,Matrix.map_apply,Matrix.one_apply]
  split <;> simp

omit [DecidableEq I] in
theorem cTrace (A : Op I) : trace (complexify A) = ((trace A:ℝ):ℂ) := by
  simp [trace,complexify]

omit [DecidableEq I] in
theorem expand (v : I → ℂ) :
    squares v = mass (fun i => (v i).re) + mass (fun i => (v i).im) := by
  simp only [squares,mass,Complex.sq_norm,Complex.normSq_apply,← sq,sum_add_distrib]

omit [DecidableEq I] in
theorem qualify (a : Bnd A 1) : UnitBound (complexify A) := by
  intro v
  have p : (fun i => ((complexify A *ᵥ v) i).re) = A *ᵥ fun i => (v i).re := by
    funext i
    simp [complexify,mulVec,dotProduct]
  have q : (fun i => ((complexify A *ᵥ v) i).im) = A *ᵥ fun i => (v i).im := by
    funext i
    simp [complexify,mulVec,dotProduct]
  rw [expand,p,q,expand]
  simpa only [one_pow,one_mul] using
    add_le_add (a.sq (fun i => (v i).re)) (a.sq (fun i => (v i).im))

theorem frame_unit (a : Ortho A) : UnitBound (complexify A) := by
  apply qualify
  refine Bnd.of_sq zero_le_one fun v => ?_
  rw [one_pow,one_mul]
  exact (a.parseval v).le

def present (U : Op I) (F : COp I) := complexify U * F * complexify Uᵀ

theorem present_unit (a : Ortho A) {F : COp I} (f : UnitBound F) : UnitBound (present A F) :=
  ((frame_unit a).mul f).mul (frame_unit a.T)

def represented (U : Op I) (x : Interval I) : Interval I := (x.1,x.2.1,present U x.2.2)

theorem present_legal (a : Ortho A) {q : List (Interval I)} (h : Legal q) :
    Legal (q.map (represented A)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ⟨(h y hy).1,present_unit a (h y hy).2⟩

omit [DecidableEq I] in
theorem times (U : Op I) (q : List (Interval I)) :
    lengthSum (q.map (represented U)) = lengthSum q ∧ bill (q.map (represented U)) = bill q := by
  simp [lengthSum,bill,Function.comp_def,represented,paid]
  rfl

end Word
end HH
