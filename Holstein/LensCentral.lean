module

public import Holstein.LensLaw
public import Holstein.MaskShare

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
open Z8 Bridge
variable [NeZero N] {R : Run} [NeZero R.m] {u : ℝ} (p : Seed d N L R v)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s)
    (z : Rich R.D.c p.hi (activities (formula (d:=d) (N:=N) (L:=L) R)))

include p r

omit [NeZero R.m] in
theorem central_fee (x : Config d N L) :
    Sheet.fee R v x = exp (Period.base R N d L v + plain R.D.meet v x) := by
  rw [Sheet.fee,Tri.plain,Period.score p.sizeL R.D,tray_run,ledger R r,← exp_add]
  unfold Period.base
  rw [sum_const_zero]
  congr 1
  ring

include z in
theorem central_price (x : Config d N L) (A : Finset (Sites d L)) :
    (add_marks R.D.meet z p.zone).w (x,A) = packet R v (fun _ => none) (x,A) := by
  have f : 2*R.m < N := by have := p.sizeN; omega
  have a := share_trace R f r p.sizeL p.hop z.toDiagram
    (Shard.realized R p.lo) v p.zone x
  rw [← tray_run,Shard.realized R p.lo v p.zone x,← Complex.ofReal_mul] at a
  have g := Complex.ofReal_injective a
  have c : (Tri.law R.D.meet (Gas.remainder p.hi (activities (formula R))) v).w x =
      Sheet.fee R v x * Net.partition (Sheet.localF R v x) univ / Period.Z R d L v := by
    rw [eq_div_iff (show Period.Z R d L v ≠ 0 from (Macro.part_pos ..).ne'),mul_comm,← g]
    rw [Sheet.fee,mul_assoc]
    simp only [Sheet.localF,Net.partition,activities,recover]
  have q : 0 < Net.partition (Sheet.localF R v x) univ := ((grid p.hi L).healthy (z.gas v p.zone x) univ).1
  change (Tri.law R.D.meet (Gas.remainder p.hi (activities (formula R))) v).w x *
    (Net.ticket dust (Sheet.localF R v x) A / Net.partition (Sheet.localF R v x) univ) = _
  rw [c,mul_div_right_comm,mul_assoc,mul_div_cancel₀ _ q.ne']
  rfl

include z in
theorem central (f : a = true ↔ 0 < v-u) (g : u ∈ Model.zone (32*R.D.c))
    (h : R.D.s.2 ≤ 1) (m : 1 ≤ (L:ℝ)*|v-u|)
    (y : Favor R.D.meet (Gas.remainder p.hi (activities (formula (d:=d) (N:=N) (L:=L) R))) u v) :
    Law a R v (v-u) (add_marks R.D.meet z p.zone) where
  toSeed := p
  choice := Or.inl rfl
  radius := h
  price := fun ⟨x,A⟩ => central_price p r z x A
  charge := by
    intro x _ A φ c
    have e : mirror (Macro.turn a 1) N = mirror (v-u) N := by
      cases a <;> simp [mirror,Macro.turn,← f]
    have d : repaint (Macro.turn a 1) φ x = repaint (v-u) φ x := by
      funext i
      unfold repaint
      rw [e]
    rw [d,central_fee p r,central_fee p r,plain_same R.D.meet v c]
  cost := by
    intro i j
    have k (x : Config d N L) (B) :
        (z.marks p.zone x).prob (fun A => B ⊆ A) ≤ (3*dust)^B.card :=
      Net.draw_sparse ..
    refine (Tri.network_bound _ p.lo p.hi p.cold z.small g p.zone y m k
      (slow_sep p.sizeL j) i j).trans ?_
    simpa only [Tri.fading,neg_sub] using fade_sep i j

end Lens
end HH
