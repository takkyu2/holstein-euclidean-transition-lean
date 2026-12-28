module

public import Holstein.ReplicaPath
public import Holstein.SewSize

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
variable (p : G → V) (q : G → W)


def copies (i : V × W) := ∑ j, if (p j,q j) = i then (1:ℝ) else 0

def repeats (j : G) := copies p q (p j,q j)

omit [Fintype V] [Fintype W] in
theorem mult (i : V × W) :
    copies p q i = ((univ.filter fun j => (p j,q j) = i).card : ℝ) := by
  simp [copies]

theorem collect {M : Type} [AddCommMonoid M] [Module ℝ M] (f : V × W → M) :
    ∑ i, copies p q i • f i = ∑ j, f (p j,q j) := by
  simp only [copies,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [ite_smul]

theorem collect_twice (f : V × W → ℝ) :
    ∑ i, copies p q i ^ 2 * f i = ∑ j, repeats p q j * f (p j,q j) := by
  simp only [sq,mul_assoc]
  exact collect p q fun i => copies p q i * f i

theorem added_group (S : Trial ρ₀) (a : Layout V) (b : Layout W) (l : Bool) :
    rel (stack S V W) (added S a b l (copies p q)) =
      ∑ j, acrossCells S l l (order a S.m) (order b S.m) (p j) (q j) := by
  rw [← collect p q (fun i => acrossCells S l l (order a S.m) (order b S.m) i.1 i.2)]
  simp only [added,stack,rel_sum,leg_pair,acrossCells,Bool.xor_self,chip,Bool.false_eq_true,↓reduceIte,Finset.smul_sum]

end Replica
end HH
