module

public import Holstein.ReplicaClose

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)


abbrev Peg (V E : Type) := V ⊕ (E × Bool)

def endAt (i : E × Bool) : V := if i.2 then (g i.1).2 else (g i.1).1

def owner : Peg V E → V := Sum.elim id (endAt g)

def key (i : E × Bool) : Peg V E :=
  if endAt g i ∈ A then .inl (endAt g i) else .inr i

def keys := (Y ×ˢ (univ : Finset Bool)).image (key g A)

omit [DecidableEq E] in
@[simp] theorem root (i : E × Bool) : owner g (key g A i) = endAt g i := by
  unfold key
  split <;> rfl

omit [DecidableEq E] in
theorem key_eq {i j : E × Bool} (h : key g A i = key g A j) :
    i = j ∨ endAt g i = endAt g j ∧ endAt g i ∈ A := by
  have e := congrArg (owner g) h
  simp only [root] at e
  by_cases z : endAt g i ∈ A
  · exact Or.inr ⟨e,z⟩
  exact Or.inl (Sum.inr.inj (by simpa [key,← e,z] using h :
    (Sum.inr i : Peg V E) = Sum.inr j))

theorem mem_keys {v : Peg V E} : v ∈ keys g A Y ↔
    ∃ e ∈ Y, ∃ b, key g A (e,b) = v := by
  simp [keys,Prod.exists]

theorem key_mem {i : E × Bool} (a : i.1 ∈ Y) : key g A i ∈ keys g A Y :=
  (mem_keys ..).mpr ⟨_,a,i.2,rfl⟩

theorem keys_card : (keys g A Y).card ≤ Y.card * 2 := by
  unfold keys
  exact card_image_le.trans (by simp)

def pin (e : ↥Y) (b : Bool) : ↥(keys g A Y) :=
  ⟨key g A (e.1,b),key_mem _ _ _ e.2⟩

def edge (e : ↥Y) := (pin g A Y e false,pin g A Y e true)

def tags (z : V → Sew.Tag) (v : ↥(keys g A Y)) := z (owner g v.1)

def raw (S : Trial ρ₀) (z : V → Sew.Tag) :=
  Sew.read S (edge g A Y) (tags g A Y z)

theorem simple (t : Neat g) : Neat (edge g A Y) :=
  t.lift (fun v => owner g v.1) (Function.Embedding.subtype (· ∈ Y))
    (by intro i;simp [edge,pin,endAt])

theorem value (D : Book ρ₀) (z : V → Sew.Tag) :
    price D (edge g A Y) (tags g A Y z) =
      ∑ e ∈ Y, Replica.gain D true (z (g e).1) (z (g e).2) := by
  simp only [Replica.price,edge,tags,pin,root,endAt,Bool.false_eq_true,↓reduceIte]
  exact Finset.sum_attach Y (fun e => Replica.gain D true (z (g e).1) (z (g e).2))

end Shard
end HH
