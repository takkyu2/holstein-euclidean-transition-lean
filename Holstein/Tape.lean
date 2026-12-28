module

public import Holstein.ReplyCap

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}

abbrev Tape (k : ℕ) := Fin k → Visit Unit
def spell (z : Tape k) : Visits := List.ofFn fun j => ((z j).dt,letterOf (z j))
def Fits (z : Tape k) := (∀ j, (z j).valid) ∧ 0 < rest (spell z)
def Matches (z : Tape k) := ∀ j, (z j).x.1 = (z j).y.1 ∧ (z j).v = (z j).u
def scaleTime (β : ℝ) (z : Tape k) : Tape k :=
  fun j => {z j with dt := β*(z j).dt}
def endTime (β : ℝ) (z : Tape k) := β * rest (spell z)
def totalOdd (z : Tape k) := (List.ofFn fun j => (z j).lag).sum
def totalLoss (z : Tape k) := (List.ofFn fun j => (z j).loss).sum
def adjust (z : Tape k) := totalOdd z - totalLoss z
def weight (z : Tape k) := exp (totalOdd z/8) * wordWeight z
def field (m : ℕ) (h : ℝ) := size (Fin m) * J * h
def scaleB (m : ℕ) (c : ℝ) := spinBeta (Fin m) c

variable {z : Tape k}

theorem Fits.legal (u : Fits z) : Moment.Legal (spell z) := by
  refine ⟨u.2.le,fun y hy => ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  exact (u.1 j).1

theorem Fits.scaled (u : Fits z) (p : 0 < b) : ∀ j, (scaleTime b z j).valid :=
  fun j => ⟨mul_pos p (u.1 j).1,(u.1 j).2⟩

theorem scaleB_pos (m : ℕ) [NeZero m] (p : 0 < c) : 0 < scaleB m c :=
  div_pos p (mul_pos (size_pos _) J_pos)

theorem Fits.after (u : Fits z) (p : 0 < b) : 0 < endTime b z := mul_pos p u.2

theorem duration (β : ℝ) (z : Tape k) :
    wordTime (endTime β z) (scaleTime β z) = β := by
  have l (q : List ℝ) : (q.map fun x => β*x).sum = β*q.sum := by
    induction q with
    | nil => simp
    | cons i q ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add]
  have h := l (List.ofFn fun j => (z j).dt)
  rw [List.map_ofFn] at h
  simp only [wordTime,endTime,Moment.rest,spell,List.map_ofFn,Function.comp_def,scaleTime]
  simp only [Function.comp_def] at h
  rw [h];ring

theorem duration_real (β : ℝ) (z : Tape k) (x : Fin k → Fin m) :
    durationSpin (endTime β z) (schedule (scaleTime β z) x) = β := by
  rw [durationSpin,schedule,List.map_ofFn]
  exact duration β z

theorem lag_schedule (β : ℝ) (z : Tape k) (x : Fin k → Fin m) :
    delaysOdd (schedule (scaleTime β z) x) = totalOdd z := by
  rw [delaysOdd,schedule,List.map_ofFn];rfl

theorem losses_schedule (β : ℝ) (z : Tape k) (x : Fin k → Fin m) :
    adjust z + delays (schedule (scaleTime β z) x) =
      delaysOdd (schedule (scaleTime β z) x) := by
  rw [lag_schedule,delays,schedule,List.map_ofFn,adjust]
  exact sub_add_cancel _ _

theorem weight_le (u : Fits z) : 0 < weight z ∧ weight z ≤ 1 := by
  have v : ∀ y ∈ List.ofFn z, Visit.valid y := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact u.1 j
  simpa only [prefactor,delaysOdd,weights,List.map_ofFn,Function.comp_def,weight,totalOdd,
    wordWeight] using prefactor_le v

end T5
end HH
