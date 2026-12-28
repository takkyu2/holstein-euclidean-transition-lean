module

public import Holstein.HarmonicDipole
public import Holstein.PairProbe

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d L : ℕ}

theorem cell_operator (R : Trial ρ₀) (x : Sites d L) :
    rel (flat (Sites d L) (Site (Fin R.m)) (Ion R.K))
      (rel (change (arrange d R.m L)) (Z8.dropPair R.m R.K x)) =
        Bundle.slot x (localD R) := by
  have h (a : Site (Fin R.m)) :
      rel (flat (Sites d L) (Site (Fin R.m)) (Ion R.K))
        (rel (change (arrange d R.m L)) (loc (I:=Z8.Index d R.m L)
          (a.1,x,a.2) (pairOp R.K))) = Bundle.slot x (loc a (pairOp R.K)) := by
    rw [← at_loc,← at_loc]
    change rel _ (rel _ (Bundle.slot (arrange d R.m L (x,a)) _)) = _
    rw [change_slot,flat_slot]
  simp only [Z8.dropPair,rel_scale,rel_sum,h,localD,cut_mean,slot_smul,slot_series]

theorem packed_dipole (R : Trial ρ₀) {x y : Sites d L} (p : x ≠ y) :
    packed R (dipole x y) = (quantum R.D.s.2)⁻¹^2 •
      rel (change (arrange d R.m L)) (Z8.transferPair R.m R.K x y) := by
  rw [packed,dipole_pack R p,rel_scale,← cell_operator R x,← cell_operator R y,
    ← rel_T,← rel_mul]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,rel_at,rel_at]
  exact congrArg ((quantum R.D.s.2)⁻¹^2 • ·) (congrArg
    (fun M : Op (Space R (Sites d L)) => M i j) (by
      rw [Z8.transferPair,rel_mul,rel_T]))

end Period
end HH
