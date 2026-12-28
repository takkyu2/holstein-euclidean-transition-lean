module

public import Holstein.TriBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

open Z8
variable {d l L N : ℕ} [NeZero l] [NeZero L] {S : Type}

def into (d : ℕ) (e : l ≤ L) : Z8.Box d l ↪ Z8.Box d L where
  toFun x i := coord (show 1*l ≤ L by simpa using e) 0 (x i)
  inj' := fun _ _ b => funext fun i => (coord_inj _ (congrFun b i)).2

def block (d : ℕ) (e : l ≤ L) := univ.map (into d e)

omit [NeZero l] [NeZero L] in
theorem in_block (e : l ≤ L) (x : Z8.Box d l) : into d e x ∈ block d e :=
  mem_map.mpr ⟨_,mem_univ _,rfl⟩

theorem straight (e : l ≤ L) (h : 3 ≤ l) (x : Z8.Box d l) (i : Fin d) (v : x i ≠ -1) :
    into d e (x+delta i true) = into d e x+delta i true := by
  funext k
  change coord (show 1*l ≤ L by simpa using e) 0 (x k+delta i true k) =
    coord (show 1*l ≤ L by simpa using e) 0 (x k)+delta i true k
  by_cases a : k = i
  · subst k
    simp only [delta,Pi.single_eq_same,ite_true]
    exact coord_next h (h.trans e) _ _ _ v
  · simp [delta,Pi.single_eq_of_ne a]

theorem corners (i : Fin d) (C : ℝ) :
    (∑ x : Z8.Box d l, if x i = -1 then C else 0) = size (Z8.Box d l)*C/l := by
  simpa [Index,Fintype.sum_prod_type,size] using face_size 1 i (-1 : Fin l) C

theorem axis_sum (h : 3 ≤ l) (f : Z8.Box d l → ℝ) :
    ∑ t ∈ axes d l, f t = ∑ i, f (delta i true) := by
  exact sum_image (fun _ _ _ _ r => (delta_inj h r).1)

end Tri
end HH
