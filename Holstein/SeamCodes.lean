module

public import Holstein.SeamBand

@[expose] public section
noncomputable section

open Finset
namespace HH
namespace Seam

open Z8 Gas

variable {d L : ℕ} [NeZero L]

/-- A vertex on the lower lip has height n. A vertex on the upper lip
has height L-k. The two tables are the path types to one representative. -/
def low (n : ℕ) : Fin 8 :=
  match n with
  | 2 => 5
  | 4 | 5 => 6
  | 6 => 7
  | _ => 0

def high (k : ℕ) : Fin 8 :=
  match k with
  | 1 => 1
  | 2 | 3 => 2
  | 4 | 6 | 7 => 3
  | 5 => 4
  | _ => 0

def code (s : Fin 6) (x : Z8.Box d L) : Fin 8 :=
  if level s x < 7 then low (level s x) else high (L - level s x)

theorem plain {s : Fin 6} {x : Z8.Box d L} (z : ¬near s x) : code s x = 0 := by
  have h : margin s x 7 := Classical.byContradiction z
  unfold margin at h
  rw [code,ite_eq_right (by omega)]
  unfold high
  split <;> first | rfl | omega

/-- The seven possible links form a tree on the eight types. -/
def link (i : ℕ) (a b : Fin 8) : Prop :=
  (i = 0 ∧ a = 1 ∧ b = 0) ∨
  (i = 1 ∧ a = 2 ∧ b = 0) ∨
  (i = 1 ∧ a = 1 ∧ b = 5) ∨
  (i = 2 ∧ a = 3 ∧ b = 0) ∨
  (i = 2 ∧ a = 4 ∧ b = 5) ∨
  (i = 2 ∧ a = 2 ∧ b = 6) ∨
  (i = 2 ∧ a = 1 ∧ b = 7)

theorem links (v : d ≤ 3) (i : Fin d) {k : ℕ} (h : 1 ≤ k) (b : k ≤ rise i) :
    link i.val (high k) (low (rise i - k)) := by
  have t : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  unfold rise at b ⊢
  rcases t with g|g|g <;> simp [g] at b ⊢ <;> interval_cases k <;> unfold link <;> decide

theorem linked (v : d ≤ 3) (e : 600 ≤ L) {s : Fin 6} {x : Z8.Box d L} {i : Fin d}
    (p : shade s x = shade s (x+delta i true)) :
    link i.val (code s x) (code s (x+delta i true)) := by
  obtain ⟨m,u⟩ := crossing e p
  have a := bound s x
  have b := rises i
  rw [code,ite_eq_right (by omega),code,ite_eq_left (by omega),
    show level s (x+delta i true) = rise i - (L - level s x) by omega]
  exact links v i (by omega) (by omega)

end Seam
end HH
