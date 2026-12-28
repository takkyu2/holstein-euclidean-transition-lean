module

public import Holstein.SeamPaths

@[expose] public section
noncomputable section

open Finset
namespace HH
namespace Seam

open Z8 Gas

variable {d L : ℕ} [NeZero L]

variable (F : Z8.Box d L × Fin d → ℝ)

def edge (x : Z8.Box d L) (k : ℕ) := if h : k < d then F (x,⟨k,h⟩) else 0

omit [NeZero L] in
theorem edge_axis (x : Z8.Box d L) (i : Fin d) : edge F x i.val = F (x,i) := by
  simp [edge,i.isLt]

/-- Integrate a completely arbitrary real bond field along the path to
the representative. No assumption on the flux of the field is used. -/
def path (x : Z8.Box d L) (a : Fin 8) : ℝ :=
  match a.val with
  | 1 => edge F x 0
  | 2 => edge F x 1
  | 3 => edge F x 2
  | 4 => edge F x 2 - edge F (x+dir 2-dir 1) 1 + edge F (x+dir 2-dir 1) 0
  | 5 => -edge F (x-dir 1) 1 + edge F (x-dir 1) 0
  | 6 => -edge F (x-dir 2) 2 + edge F (x-dir 2) 1
  | 7 => -edge F (x-dir 2) 2 + edge F (x-dir 2) 0
  | _ => 0

def potential (s : Fin 6) (x : Z8.Box d L) := path F x (code s x)

theorem integrate (x : Z8.Box d L) {i : ℕ} {a b : Fin 8} (p : link i a b) :
    path F x a - path F (x+dir i) b = edge F x i := by
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [path]

theorem gradient (v : d ≤ 3) (e : 600 ≤ L) {s : Fin 6} {x : Z8.Box d L} {i : Fin d}
    (p : shade s x = shade s (x+delta i true)) :
    potential F s x - potential F s (x+delta i true) = F (x,i) := by
  have z := integrate F x (linked v e p)
  rw [dir_axis,edge_axis] at z
  exact z

end Seam
end HH
