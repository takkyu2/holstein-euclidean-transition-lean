module

public import Holstein.LensCap

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Marks
variable {ρ₀ : Option Bool} {m n N K : ℕ}

def renumber (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Site (Fin m)) :=
  Equiv.prodCongr (Equiv.refl Bool) σ

theorem sums (σ : Equiv.Perm (Fin m)) (u : Infinity (Fin m)) :
    readZ (change (renumber σ) u) = readZ u := by
  have h (b : Bool) : (∑ j, zsite (change (renumber σ) u (b,j)).1) =
      ∑ j, zsite (u (b,j)).1 :=
    (Fintype.sum_equiv σ _ _ fun j => by
      rw [show (b,σ j) = renumber σ (b,j) from rfl,change_here]).symm
  rw [readZ,readZ,h,h]

theorem uncut_same (σ : Equiv.Perm (Fin m)) (o : Option Bool) (w r : ℝ)
    (a : Color) (k : ℤ) (u v : Infinity (Fin m)) :
    Port.uncut o (Fin m) w r a k (change (renumber σ) u) (change (renumber σ) v) =
      Port.uncut o (Fin m) w r a k u v := by
  have q : bareBand (Fin m) r k (change (renumber σ) u) (change (renumber σ) v) =
      bareBand (Fin m) r k u v := by
    dsimp only [bareBand]
    split <;> exact power_name ..
  cases o <;> simp only [Port.uncut,singleBare,axialBare,axialFull] <;>
    split_ifs <;> simp [diagonal_apply,sums,q]

theorem full_same (R : Trial ρ₀) (σ : Equiv.Perm (Fin R.m))
    (a : Color) (θ : ℝ) (u : ℂ) (i j : Basis (Fin R.m) R.K) :
    Port.full R.m R.K R.D a u θ (change (renumber σ) i) (change (renumber σ) j) =
      Port.full R.m R.K R.D a u θ i j := by
  simp only [Port.full,filterOp,Matrix.smul_apply,diagonal_mul,Matrix.sum_apply,complexify,
    Matrix.map_apply,sectionOp,submatrix_apply,change_number,uncut_same,sums]

theorem gate_name (σ : Equiv.Perm (Site (Fin m))) (t : ℝ) (p : Pick m)
    (i j : Basis (Fin m) K) :
    gate (p.map σ) t (change σ i) (change σ j) = gate p t i j := by
  cases p <;> simp [gate,change_here]

end Lens
end HH
