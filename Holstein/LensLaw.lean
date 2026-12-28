module

public import Holstein.LensTicket
public import Holstein.SheetDecay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable [NeZero N] [NeZero S.m] {b : ℝ} {P : Wall.Dist (Tri.Sample d N L)}
open Z8

def packet (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (w : Picks S (Sites d L))
    (y : Tri.Sample d N L) :=
  Sheet.fee S v y.1 / Period.Z S d L v * Net.ticket dust (marks S v w y.1) y.2

structure Law (a : Bool) (S : Trial ρ₀) [NeZero S.m] (v b : ℝ)
    (P : Wall.Dist (Tri.Sample d N L)) : Prop extends Seed d N L S v where
  choice : ρ₀ = none ∨ ρ₀ = some a
  radius : S.D.s.2 ≤ 1
  price : ∀ z, P.w z = packet S v (fun _ => none) z
  charge : ∀ {x : Config d N L}, Sheet.keep ρ₀ x → ∀ {A φ},
    Web.ConstantOn (grid hi L).stars (troubled b x ∪ A) φ →
      Sheet.fee S v (repaint (Macro.turn a 1) φ x) = Sheet.fee S v x
  cost : ∀ i j, P.prob (onNet hi b i j) ≤ 3 * exp (-(sep i j:ℝ)/4)

theorem outside (p : Sheet.Panel d N L a S v) :
    Law a S v (Sheet.wind ρ₀ a) p.marked where
  toSeed := seed p
  choice := Sheet.choice p
  radius := p.view.limit.2
  price := fun ⟨x,A⟩ => Sheet.weight p x A
  charge := fun {_} h {_ _} g => Sheet.basic_fee p h g
  cost := fun i j => (Sheet.walk p (slow_sep p.sizeL j) i j).trans
    ((Sheet.damp i j).trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num)))

theorem packet_nn (p : Seed d N L S v) (w : Picks S (Sites d L)) (z : Tri.Sample d N L) :
    0 ≤ packet S v w z :=
  mul_nonneg (div_nonneg (Sheet.fee_pos _ _ _).1 (Macro.part_pos ..).le)
    (Net.ticket_nn dust_pos (by linarith [dust_le]) (inflated p w z.1) z.2)

theorem Law.control (p : Law a S v b P) (w : Picks S (Sites d L)) {i j : Sites d L}
    (h : ∀ l, l ≠ i → l ≠ j → w l = none) (z : Tri.Sample d N L) :
    |packet S v w z * align i j z.1| ≤ cap * P.w z := by
  rw [abs_mul,abs_of_nonneg (packet_nn p.toSeed w z)]
  refine (mul_le_of_le_one_right (packet_nn p.toSeed w z) (abs_cos_le_one _)).trans ?_
  rw [p.price,packet,packet,empty_marks,mul_left_comm cap]
  exact mul_le_mul_of_nonneg_left (ticket_le p.toSeed w z.1 h _)
    (div_nonneg (Sheet.fee_pos _ _ _).1 (Macro.part_pos ..).le)

end Lens
end HH
