module

public import Holstein.OpenCube

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}

def shiftedBox (a : Z8.Box d L) := univ.filter fun x => x-a ∈ openBox d L

@[simp] theorem in_shifted (x a : Z8.Box d L) :
    x ∈ shiftedBox a ↔ x-a ∈ openBox d L := by simp [shiftedBox]

theorem clear_faces (s : 2*E.card < L) :
    ∃ a : Z8.Box d L, ∀ e ∈ E, e.1 ∈ shiftedBox a ∧ dst e ∈ shiftedBox a := by
  have p (j : Fin d) : ∃ t : Fin L, ∀ e ∈ E, e.1 j ≠ t ∧ dst e j ≠ t := by
    let A := E.image (fun e => e.1 j) ∪ E.image (fun e : Z8.Box d L × Z8.Box d L => dst e j)
    have h : A.card < (univ : Finset (Fin L)).card := by
      have h := (card_union_le (E.image (fun e => e.1 j)) (E.image (fun e : Z8.Box d L × Z8.Box d L => dst e j))).trans
        (Nat.add_le_add card_image_le card_image_le)
      rw [card_univ,Fintype.card_fin]
      unfold A
      omega
    obtain ⟨t,_,v⟩ := exists_mem_notMem_of_card_lt_card h
    refine ⟨t,fun e g => ⟨fun z => v (mem_union.mpr (.inl ?_)),fun z => v (mem_union.mpr (.inr ?_))⟩⟩
    · exact mem_image.mpr ⟨_,g,z⟩
    · exact mem_image.mpr ⟨_,g,z⟩
  choose a h using p
  refine ⟨a,fun e g => ?_⟩
  simp only [in_shifted,openBox,mem_filter,mem_univ,true_and,Pi.sub_apply,sub_ne_zero]
  exact ⟨fun j => (h j e g).1,fun j => (h j e g).2⟩

theorem shifted_thin (a : Z8.Box d L) (u : M.dirs = axes d L) (m : 2 ≤ d) :
    M.Thin (shiftedBox a) := by
  intro t ht
  obtain ⟨i,z⟩ := M.axis_thin u m t ht
  exact ⟨a+i,fun n => by rw [in_shifted,show a+i+n • t-a = i+n • t by abel];exact z n⟩

theorem shifted_lane {t r : Z8.Box d L} (a : Z8.Box d L)
    (z : M.Lane (openBox d L) t r) : M.Lane (shiftedBox a) t r := by
  have v (s : Z8.Box d L) (h : ∀ x, ∃ n : ℕ, x+n • s ∉ openBox d L) (x) :
      ∃ n : ℕ, x+n • s ∉ shiftedBox a := by
    obtain ⟨n,j⟩ := h (x-a)
    exact ⟨n,fun r => j (by rw [show x-a+n • s=x+n • s-a by abel];exact (in_shifted ..).mp r)⟩
  exact ⟨z.1,z.2.1,v _ z.2.2.1,v _ z.2.2.2.1,z.2.2.2.2⟩

end Wall.Model
end HH
