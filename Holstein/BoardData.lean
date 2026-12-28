module

public import Holstein.ShardDiagram

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

structure Board (V E : Type) where
  g : E → V × V
  Y : Finset E
  side : V → Bool
  boss : V → V
  bind : ∀ i ∈ Y, side (g i).1 = side (g i).2 → boss (g i).1 = boss (g i).2

namespace Board

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)

def centers := M.Y.image (fun i => M.boss (M.g i).1) ∪ M.Y.image (fun i => M.boss (M.g i).2)

def holds (v : V) := M.side v = b ∧ M.boss v ∈ I

def pool := (keys M.g A M.Y).filter fun k => M.side (owner M.g k) = b ∧ M.boss (owner M.g k) ∈ I

def inner := M.Y.filter fun i => M.side (M.g i).1 = b ∧ M.side (M.g i).2 = b ∧ M.boss (M.g i).1 ∈ I

def rim := M.Y.filter fun i => M.side (M.g i).1 ≠ M.side (M.g i).2

def dir (i : E) := !(M.side (M.g i).1 == b)
def port (i : E) := endAt M.g (i,M.dir b i)
def wires := M.rim.filter fun i => M.boss (M.port b i) ∈ I

omit [DecidableEq V] [DecidableEq E] in
theorem port_side {i : E} (t : i ∈ M.rim) : M.side (M.port b i) = b := by
  have d := (mem_filter.mp t).2
  unfold port endAt dir
  cases a : M.side (M.g i).1 <;> cases f : M.side (M.g i).2 <;> cases b <;> simp_all

omit [DecidableEq E] in
theorem link {i : E} (t : i ∈ M.inner b I) :
    i ∈ M.Y ∧ M.holds b I (M.g i).1 ∧ M.holds b I (M.g i).2 := by
  obtain ⟨a,c,d,e⟩ := mem_filter.mp t
  exact ⟨a,⟨c,e⟩,⟨d,M.bind i a (c.trans d.symm) ▸ e⟩⟩

omit [DecidableEq E] in
theorem place {i : E} (t : i ∈ M.wires b I) :
    i ∈ M.Y ∧ M.holds b I (M.port b i) := by
  obtain ⟨a,c⟩ := mem_filter.mp t
  exact ⟨(mem_filter.mp a).1,M.port_side _ a,c⟩

end Board

end Shard
end HH
