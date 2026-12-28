module

public import Holstein.ReplicaPort

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Replica

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bridge Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable {a : Layout V} {b : Layout W} {g : E → Arc (V ⊕ W)}
    (m : ℕ) (h : straight g (chain a b)) (l : Bool) (n : V × W → ℝ)


def turn (n : V × W → ℝ) (i : V × W) : Arc (V ⊕ W) :=
  ⟨.inl i.1,.inr i.2,(by simp),false,n i⟩

def curves (g : E → Arc (V ⊕ W)) (n : V × W → ℝ) : E ⊕ (V × W) → Arc (V ⊕ W) :=
  Sum.elim g (turn n)

def path : Paths m (curves g n)
  | .inl (v,e) => routes m h (.inl (v,e))
  | .inr (.inl i,r,j) => routes m h (.inr (i,r,j))
  | .inr (.inr i,r,j) => via (order a m) (order b m) l (i.1,r,j) (i.2,r,j) (n i)

omit [Fintype V] [Fintype W] in
theorem order_both (a : Layout V) (b : Layout W) :
    order (chain a b) m = both (order a m) (order b m) := by
  have extLayout (u v : Layout (Atom (V ⊕ W) m)) (w : u.front = v.front) : u = v := by
    cases u;cases v;cases w;rfl
  suffices d : (order (chain a b) m).front = (both (order a m) (order b m)).front by
    exact extLayout _ _ d
  funext ⟨x,i⟩ ⟨y,j⟩
  cases x <;> cases y <;> simp [order,Sew.row,Join.chain,Join.both,Layout.pull,apartSites]

def added (S : Trial ρ₀) (a : Layout V) (b : Layout W) (l : Bool) (n : V × W → ℝ) :=
  ∑ i : V × W, ∑ r, ∑ j : Fin S.m, localHop S.K
    (echo (i.1,r,j) (i.2,r,j) (n i))
    (via (order a S.m) (order b S.m) l (i.1,r,j) (i.2,r,j) (n i))

theorem plus (S : Trial ρ₀) :
    network S.K (Relay.wire S.m (curves g n)) (path S.m h l n) =
      Sew.flow S (Sew.ends g) (both (order a S.m) (order b S.m)) + added S a b l n := by
  rw [← order_both,← joined S h,network,network,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type (α₁:=E ⊕ (V × W)),Fintype.sum_sum_type (α₁:=E) (α₂:=V × W),
    Fintype.sum_prod_type (α₁:=E),← add_assoc]
  simp only [Fintype.sum_prod_type (α₁:=Bool) (α₂:=Fin S.m)]
  rfl

end Replica
end HH
