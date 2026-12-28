module

public import Holstein.SeaBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sea

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}

def stick (i : Roads d L) := vec (fun j => if j=i then (1:ℝ) else 0)

def cube (d L : ℕ) := (univ : Finset (Roads d L)).toList.map stick

def average (P : Glow.Field d L → ℝ≥0∞) := circle (cube d L) P 0

def bounded (F : Glow.Field d L) := ∀ i, |F i| ≤ π

def unused (r : List (Roads d L)) (F : Glow.Field d L) :=
  ∀ i ∈ r, F i = 0

section
omit [NeZero L]

theorem adjust_same (p : F i = 0) (t : ℝ) : (F+t • stick i) i = t := by
  simp [stick,vec_eval,p]

theorem adjust_other (e : j ≠ i) (F : Glow.Field d L) (t : ℝ) :
    (F+t • stick i) j = F j := by simp [stick,vec_eval,e]

theorem unused.next (h : unused (i::r) F) (p : i ∉ r) (t : ℝ) :
    unused r (F+t • stick i) := by
  intro j m
  rw [adjust_other (fun e : j=i => p (e ▸ m))]
  exact h _ (List.mem_cons_of_mem _ m)

theorem cube_mono (p : ∀ G, bounded G → O G ≤ P G)
    (e : r.Nodup) (h : unused r F) (u : bounded F) :
    circle (r.map stick) O F ≤ circle (r.map stick) P F := by
  induction r generalizing F with
  | nil => exact p _ u
  | cons i r ih =>
    obtain ⟨t,w⟩ := List.nodup_cons.mp e
    simp only [List.map_cons,circle]
    refine setLIntegral_mono' measurableSet_Ioc fun y g =>
      ih w (h.next t y) ?_
    intro j
    by_cases a : j=i
    · subst j
      rw [adjust_same (h _ List.mem_cons_self)]
      exact abs_le.mpr ⟨g.1.le,g.2⟩
    rw [adjust_other a]
    exact u _

theorem average_mono (p : ∀ G, bounded G → O G ≤ P G) : average O ≤ average P :=
  cube_mono p (nodup_toList _) (fun _ _ => rfl) (fun _ => by simp [pi_pos.le])

end

end Sea
end HH
