module

public import Holstein.ReplicaCount

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Replica

open Word Matrix Heat Flow Macro Phase Port Bridge Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (p : G → V) (q : G → W)
variable {a : Layout V} {b : Layout W} {g : E → Arc V} {k : F → Arc W}
    (h : straight g a) (r : straight k b)


def banked (g : E → Arc V) (k : F → Arc W) : E ⊕ F → Arc (V ⊕ W)
  | .inl i => ⟨.inl (g i).src, .inl (g i).dst,
      fun e => (g i).diff (Sum.inl.inj e),(g i).direct,(g i).amp⟩
  | .inr j => ⟨.inr (k j).src, .inr (k j).dst,
      fun e => (k j).diff (Sum.inr.inj e),(k j).direct,(k j).amp⟩

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F] in
theorem ordered (h : straight g a) (r : straight k b) : straight (banked g k) (chain a b) := by
  rintro (i|i)
  · exact h i
  exact r i

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F] in
theorem both_ends (g : E → Arc V) (k : F → Arc W) :
    Sew.ends (banked g k) = blocks (Sew.ends g) (Sew.ends k) := by
  funext i;cases i <;> rfl

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F] in
theorem separate (u : distinct g) (v : distinct k) (n : V × W → ℝ) :
    distinct (curves (banked g k) n) := by
  rintro ((i|i)|⟨s,t⟩) ((j|j)|⟨x,y⟩) <;>
    simp [curves,turn,banked]
  · exact u i j
  · exact fun h f => False.elim ((g i).diff (h.trans f.symm))
  · exact v i j
  · exact fun h f => False.elim ((k i).diff (h.trans f.symm))
  exact fun h f => ⟨h,f⟩

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] in
theorem small (h : straight g a) (r : straight k b) {N : ℕ}
    (i : 1 ≤ N) (j : Fintype.card G ≤ N) :
    Limited N (curves (banked g k) (copies p q)) := by
  rintro (e|e)
  · exact ⟨⟨1,by omega⟩,by simpa [curves] using (ordered h r e).2.1⟩
  refine ⟨⟨(univ.filter fun a => (p a,q a) = e).card,?_⟩,mult p q e⟩
  exact Nat.lt_succ_of_le ((card_filter_le _ _).trans ((card_univ).trans_le j))

end Replica
end HH
