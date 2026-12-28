module

public import Holstein.ShardStreets

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {d L N : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L)
    (S : Trial ρ₀) (x : Tri.Config d N L)
open Period


theorem both_near (v : d ≤ 3) {A : Finset (Sites d L)} {i : Roads d L}
    (h : i ∈ touch (streets d L) A) :
    (streets d L i).1 ∈ (grid v L).halo A ∧ (streets d L i).2 ∈ (grid v L).halo A := by
  rcases (mem_touch ..).mp h with t|t
  · exact ⟨(grid v L).extend _ t,(grid v L).halo_mem.mpr ⟨_,t,adjacent v i⟩⟩
  exact ⟨(grid v L).halo_mem.mpr ⟨_,t,(grid v L).sym (adjacent v i)⟩,(grid v L).extend _ t⟩

theorem isolated (v : d ≤ 3) {A B : Finset (Sites d L)} (p : (grid v L).apart A B) :
    Disjoint (touch (streets d L) A) (touch (streets d L) B) := by
  refine disjoint_left.mpr fun i t h => ?_
  rcases (mem_touch ..).mp h with w|w
  · exact disjoint_left.mp p (both_near v t).1 w
  exact disjoint_left.mp p (both_near v t).2 w

theorem around (v : d ≤ 3) (u : ℝ) (A : Finset (Sites d L)) {y : Tri.Config d N L}
    (p : Wall.Same ((grid v L).halo A) x y) :
    real (streets d L) S x u A = real (streets d L) S y u A := by
  refine congrArg Complex.re (support _ _ S _ ?_)
  intro i h
  exact ⟨congrArg (Period.styleU S.D u) (p _ (both_near v h).1),
    congrArg (Period.styleU S.D u) (p _ (both_near v h).2)⟩

theorem all_marks (a : 2 ≤ d) (u : ℂ) :
    mark (streets d L) S x u univ =
      Marks.graph S (streets d L) x u * (exp (-totalW S.D x) : ℝ) := by
  rw [mark,full _ _ _ (cover L a)]
  simp only [toll]
  rfl

theorem relocate (a : 2 ≤ d) (u : ℝ) (i : Sites d L) :
    real (streets d L) S (Wall.shiftSite i x) u univ = real (streets d L) S x u univ := by
  have q : totalW S.D (Wall.shiftSite i x) = totalW S.D x :=
    Fintype.sum_equiv (Equiv.prodCongr (Equiv.addLeft i) (Equiv.refl _)) _ _ fun e =>
      by simp [streets,Wall.shiftSite,add_assoc]
  rw [real,real,all_marks _ _ a,all_marks _ _ a,Marks.shift,q]

def formula (S : Trial ρ₀) : Gas.Activities d N L := fun u x => real (streets d L) S x u

theorem realized (a : 2 ≤ d) : Period.Realized (d:=d) (N:=N) (L:=L) S (formula S) := by
  intro u _ y
  rw [formula,Complex.ofReal_mul,real_eq,all_marks _ _ a,mul_left_comm,
    ← Complex.ofReal_mul,← exp_add,add_neg_cancel,exp_zero,Complex.ofReal_one,mul_one]
  rfl

end Shard
end HH
