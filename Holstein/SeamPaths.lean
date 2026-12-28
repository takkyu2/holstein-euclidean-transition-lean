module

public import Holstein.SeamCodes

@[expose] public section
noncomputable section

open Finset
namespace HH
namespace Seam

open Z8 Gas

variable {d L : ℕ} [NeZero L]

def dir (k : ℕ) : Z8.Box d L := if h : k < d then delta ⟨k,h⟩ true else 0

theorem dir_axis (i : Fin d) : (dir i.val : Z8.Box d L) = delta i true := by
  simp [dir,i.isLt]

def offset (a : Fin 8) : Z8.Box d L :=
  match a.val with
  | 1 => dir 0
  | 2 => dir 1
  | 3 => dir 2
  | 4 => dir 2 - dir 1 + dir 0
  | 5 => -dir 1 + dir 0
  | 6 => -dir 2 + dir 1
  | 7 => -dir 2 + dir 0
  | _ => 0

def rep (s : Fin 6) (x : Z8.Box d L) := x + offset (code s x)

theorem joined {i : ℕ} {a b : Fin 8} (p : link i a b) :
    (offset a : Z8.Box d L) = dir i + offset b := by
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [offset,sub_eq_add_neg,← add_assoc]

theorem rep_edge (v : d ≤ 3) (e : 600 ≤ L) {s : Fin 6} {x : Z8.Box d L} {i : Fin d}
    (p : shade s x = shade s (x+delta i true)) :
    rep s x = rep s (x+delta i true) := by
  rw [rep,rep,joined (linked v e p),dir_axis,add_assoc]

/-- A total of eight possible inverse translations, independent of d and L. -/
def fiber (z : Z8.Box d L) := univ.image fun a : Fin 8 => z - offset a

theorem small (z : Z8.Box d L) : (fiber z).card ≤ 8 :=
  card_image_le.trans (by simp)

theorem covers (s : Fin 6) (x : Z8.Box d L) : x ∈ fiber (rep s x) :=
  mem_image.mpr ⟨code s x,mem_univ _,add_sub_cancel_right ..⟩

end Seam
end HH
