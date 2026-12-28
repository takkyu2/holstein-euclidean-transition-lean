module

public import Holstein.SeamPaths

@[expose] public section
noncomputable section

open Finset
namespace HH
namespace Seam

open Z8 Gas

variable {d L : ℕ} [NeZero L]

variable {s : Fin 6} {x : Z8.Box d L} {r : ℕ}

theorem relax (h : margin s x (r+7)) : margin s x r := by
  unfold margin at *
  omega

theorem return_pos (e : 600 ≤ L) (k : ℕ) (h : margin s (x+dir k) (r+7)) :
    margin s x r := by
  by_cases a : k < d
  · rw [dir,dite_eq_left a] at h
    exact back e _ h
  rw [dir,dite_eq_right a,add_zero] at h
  exact relax h

theorem return_neg (e : 600 ≤ L) (k : ℕ) (h : margin s (x-dir k) (r+7)) :
    margin s x r := by
  by_cases a : k < d
  · rw [dir,dite_eq_left a] at h
    have z := forward e ⟨k,a⟩ h
    rwa [sub_add_cancel] at z
  rw [dir,dite_eq_right a,sub_zero] at h
  exact relax h

theorem return_path (e : 600 ≤ L) (a : Fin 8) (h : safe s (x+offset a)) :
    ¬near s x := by
  have m : margin s (x+offset a) (7+7+7+7) := by
    unfold safe margin at *
    omega
  suffices t : margin s x 7 from fun u => u t
  fin_cases a <;> simp [offset,← add_assoc,← sub_eq_add_neg] at m
  · exact relax (relax (relax m))
  · exact relax (relax (return_pos e 0 m))
  · exact relax (relax (return_pos e 1 m))
  · exact relax (relax (return_pos e 2 m))
  · rw [← add_sub_assoc] at m
    exact return_pos e 2 (return_neg e 1 (return_pos e 0 m))
  · exact relax (return_neg e 1 (return_pos e 0 m))
  · exact relax (return_neg e 2 (return_pos e 1 m))
  exact relax (return_neg e 2 (return_pos e 0 m))

theorem fixed (e : 600 ≤ L) (u : safe s (rep s x)) : rep s x = x := by
  rw [rep,plain (return_path e (code s x) u)]
  simp [offset]

end Seam
end HH
