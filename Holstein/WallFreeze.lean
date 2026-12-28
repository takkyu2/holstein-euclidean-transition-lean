module

public import Holstein.OpenCube
public import Holstein.WallTwin

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}

def dye (x : V → S) (i : V) := ink (M.col (x i))

def flaws (x : V → S) := M.bad (M.dye x)

def FixedEnds (B : Finset (V × V)) (P : (V → S) → Prop) :=
  (∀ x, P x → B ⊆ M.flaws x) ∧
  (∀ x y, P x → P y → ∀ e ∈ B,
    M.col (x e.1) = M.col (y e.1) ∧ M.col (x (dst e)) = M.col (y (dst e)))

def Pattern (B : Finset (V × V)) (a : ↥B → Color × Color) (x : V → S) :=
  ∀ e : ↥B, (M.col (x e.val.1),M.col (x (dst e.val))) = a e

omit [DecidableEq V] in
theorem in_flaws {x : V → S} : e ∈ M.flaws x ↔
    e ∈ M.links ∧ M.col (x e.1) ≠ M.col (x (dst e)) := by
  simp only [flaws,bad,mem_filter,dye,ne_eq,ink_inj.eq_iff]

theorem fix_more {P : (V → S) → Prop} (a : ↥E → Color × Color)
    (v : M.FixedEnds B P) :
    M.FixedEnds (B ∪ E) (fun x => P x ∧ E ⊆ M.flaws x ∧ M.Pattern E a x) := by
  refine ⟨fun x h => union_subset (v.1 _ h.1) h.2.1,?_⟩
  intro x y l z e b
  rcases mem_union.mp b with b|b
  · exact v.2 _ _ l.1 z.1 e b
  exact Prod.mk.inj ((l.2.2 ⟨e,b⟩).trans (z.2.2 ⟨e,b⟩).symm)

variable [Fintype S] {p : Dist (V → S)} {κ : ℝ}

def Sparse (B : Finset (V × V)) (κ : ℝ) (p : Dist (V → S)) :=
  ∀ E, Disjoint E B → p.prob (fun x => E ⊆ M.flaws x) ≤ 9^E.card * exp (-(E.card:ℝ)*κ)

theorem sparse_of_records (h : ∀ E, Disjoint E B → E.Nonempty →
    ∀ a, p.prob (fun x => E ⊆ M.flaws x ∧ M.Pattern E a x) ≤ exp (-(E.card:ℝ)*κ)) :
    M.Sparse B κ p := by
  intro E d
  rcases E.eq_empty_or_nonempty with t|t
  · subst E
    simpa using p.prob_le_one (fun x => ∅ ⊆ M.flaws x)
  refine (p.cover univ (fun a x => E ⊆ M.flaws x ∧ M.Pattern E a x)
    (fun x _ v => ⟨_,mem_univ _,v,fun _ => rfl⟩)).trans ?_
  refine (sum_le_sum fun a _ => h E d t a).trans_eq ?_
  have c : Fintype.card (Color × Color) = 9 := by decide
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,c,Fintype.card_coe]
  push_cast
  rfl

end Wall.Model
end HH
