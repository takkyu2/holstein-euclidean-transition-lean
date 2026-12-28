module

public import Holstein.SeamHeight

@[expose] public section
noncomputable section

open Finset
namespace HH
namespace Seam

open Z8 Gas

variable {d L : ℕ} [NeZero L]

def margin (s : Fin 6) (x : Z8.Box d L) (r : ℕ) : Prop :=
  r ≤ level s x ∧ level s x + r < L

def safe (s : Fin 6) (x : Z8.Box d L) : Prop := margin s x 32

def near (s : Fin 6) (x : Z8.Box d L) : Prop := ¬margin s x 7

def shade (s : Fin 6) (x : Z8.Box d L) := decide (level s x % 2 = 0)

variable {s t : Fin 6} {x : Z8.Box d L} {r : ℕ}

theorem far (u : safe s x) : ¬near s x := by
  unfold safe margin at u
  exact fun n => n (by unfold margin; omega)

/-- At most one of the six expanded cuts reaches any one cell. -/
theorem unique (e : 600 ≤ L) (u : ¬safe s x) (w : ¬safe t x) : s = t := by
  unfold safe margin at u w
  rw [translate e] at u w
  have z := (raw x).isLt
  apply Fin.ext
  split_ifs at u w <;> omega

theorem separate (e : 600 ≤ L) (a : s ≠ t) (u : near s x) : ¬near t x :=
  fun w => a (unique e (fun h => far h u) (fun h => far h w))

theorem forward (e : 600 ≤ L) (i : Fin d) (u : margin s x (r+7)) :
    margin s (x+delta i true) r := by
  have h := rises i
  unfold margin at *
  rw [axis e,ite_eq_left (by omega)]
  omega

theorem back (e : 600 ≤ L) (i : Fin d) (u : margin s (x+delta i true) (r+7)) :
    margin s x r := by
  have h := rises i
  have w := bound s x
  unfold margin at *
  rw [axis e] at u
  split at u <;> omega

theorem away (v : d ≤ 3) (e : 600 ≤ L) {y : Z8.Box d L} (u : safe s x)
    (p : y ∈ (grid v L).stars x) : ¬near s y := by
  rcases mem_insert.mp p with rfl|b
  · exact far u
  have g : margin s x (7+7) := by unfold safe margin at *; omega
  rcases mem_union.mp b with a|a <;> obtain ⟨w,k,rfl⟩ := mem_image.mp a <;>
    obtain ⟨i,_,rfl⟩ := mem_image.mp k
  · exact fun n => n (forward e i g)
  exact fun n => n (back e i (by rw [sub_add_cancel];exact g))

theorem crossing (e : 600 ≤ L) {i : Fin d}
    (q : shade s x = shade s (x+delta i true)) :
    L ≤ level s x + rise i ∧ level s (x+delta i true) = level s x + rise i - L := by
  simp only [shade,decide_eq_decide] at q
  have z := axis e s x i
  split at z
  · have := rises i
    omega
  exact ⟨by omega,z⟩

theorem endpoints (e : 600 ≤ L) {i : Fin d}
    (q : shade s x = shade s (x+delta i true)) :
    near s x ∧ near s (x+delta i true) := by
  obtain ⟨a,b⟩ := crossing e q
  have h := rises i
  have w := bound s x
  unfold near margin
  omega

end Seam
end HH
