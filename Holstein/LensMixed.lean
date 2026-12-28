module

public import Holstein.LensSeed

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable (p : Seed d N L S v) (w : Picks S (Sites d L)) (x : Config d N L)

def marks (S : Trial ρ₀) (v : ℝ) (w : Picks S (Sites d L)) (x : Config d N L) :=
  mob (value (streets d L) S v w x)

theorem empty_marks : marks S v (fun _ => none) x = Sheet.localF S v x := rfl

theorem factor {A B : Finset (Sites d L)} (g : (grid p.hi L).apart A B) :
    marks S v w x (A ∪ B) = marks S v w x A * marks S v w x B := by
  refine mob_factor _ (Disjoint.mono_left ((grid p.hi L).extend _) g)
    (fun I q J r => parts _ S v w x I J (isolated p.hi ?_))
  exact Disjoint.mono (biUnion_subset_biUnion_of_subset_left (grid p.hi L).stars q) r g

include p in
theorem activity (A : Finset (Sites d L)) :
    |marks S v w x A| ≤ (Net.dilute * Web.dust) ^ A.card := by
  have m : Fold.margin S.D.c ≤ Net.dilute * Web.dust := by
    unfold Fold.margin
    refine mul_le_mul_of_nonneg_left ?_ Net.dilute_pos.le
    have b : Tri.tolerance S.D.c ≤ Web.dust := exp_le_exp.mpr (by linarith [p.cold])
    linarith [Web.dust_pos]
  let z := observe S v w x
  let f := fun B => Shard.weight (streets d L) B S z
  have k (B) : f B = ↑(value (streets d L) S v w x B) := (real_eq ..).symm
  rw [marks,← Real.norm_eq_abs,← Complex.norm_real,← Fold.mob_real k]
  refine le_trans ?_ (pow_le_pow_left₀ (Fold.margin_pos p.cold).le m _)
  have y := in_radius S x (Fold.near_tube p.zone)
  have r : Replica.Within (radius S.D) z := ⟨y.tilt,y.angle⟩
  obtain ⟨ε,u⟩ := p.sharp
  obtain ⟨s,b,R,l,j,g⟩ := Seam.centers p.hi p.period A
  apply Fold.local_test _ (bg_ge S.D)
    (Fold.margin_pos p.cold).le ((Fold.margin_le p.cold).trans (by norm_num [Net.dilute])) l g
  intro B e
  let M := Shard.cut p.hi p.period j A
  exact M.passes B S _ u.toAccurate (street_neat d p.sizeL) r
    (Shard.good p.hi p.period j p.lo l) p.hop (touch_size p.hi) rfl l e u.error

theorem light : (grid p.hi L).Light (marks S v w x) := by
  refine ⟨(mob_empty _).trans ?_,fun _ _ e => factor p w x e,fun A =>
    (activity p w x A).trans (pow_le_pow_left₀ (mul_nonneg Net.dilute_pos.le Web.dust_pos.le)
      (mul_le_of_le_one_right Net.dilute_pos.le (by linarith [Web.dust_le])) _)⟩
  simp only [value,Shard.zero,Complex.one_re]

theorem inflated : (grid p.hi L).Light (Net.inflate Web.dust (marks S v w x)) :=
  Net.light_inflate (light p w x) Web.dust_pos (activity p w x)

end Lens
end HH
