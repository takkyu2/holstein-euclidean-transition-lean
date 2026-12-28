module

public import Holstein.LensBound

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
open scoped Classical
variable {i j : Sites d L} {w u : Picks S (Sites d L)}

open Marks
variable {m : ℕ}

def change (a : Bool) (σ : Equiv.Perm (Fin m)) (w : Pick m) : Pick m :=
  if a then Option.map (renumber σ) (Option.map (swapGroups _) w) else w

omit [NeZero N] in
theorem all_marks (p : Law a S v b P) (σ : Equiv.Perm (Fin S.m)) (w : Picks S (Sites d L))
    {x : Config d N L} (k : Sheet.keep ρ₀ x) :
    marks S v (change a σ ∘ w) (mirror (Macro.turn a 1) N ∘ x) = marks S v w x := by
  cases a
  · rw [mirror,ite_eq_right (by norm_num [Macro.turn])]
    exact Lens.turn S v w x
  rw [mirror,ite_eq_left (by norm_num [Macro.turn])]
  exact (names S v (Option.map (swapGroups _) ∘ w) (Tri.flip N ∘ x) σ).trans
    (flip S v w x p.choice k)

theorem move (p : Law a S v b P) (σ : Equiv.Perm (Fin S.m))
    (z : Tri.Sample d N L)
    (h : ∀ l, u l = if groupAt p.hi b j z l then change a σ (w l) else w l) :
    packet S v u (Sheet.flipAt p.hi b (Macro.turn a 1) j z) = packet S v w z := by
  let φ := groupAt p.hi b j z
  have g : Web.ConstantOn (grid p.hi L).stars (troubled b z.1 ∪ z.2) φ := flag_on _ _ j
  change Sheet.fee S v (repaint (Macro.turn a 1) φ z.1) / _ *
    Net.ticket dust (marks S v u (repaint _ φ z.1)) z.2 = Sheet.fee S v z.1 / _ * _
  by_cases k : Sheet.keep ρ₀ z.1
  · rw [p.charge k g]
    refine congrArg (_ * ·) (exchange_ticket p.toSeed (all_marks p σ w k) (φ:=φ) ?_ ?_ ?_)
    · intro i e
      exact ⟨(h i).trans (ite_eq_left e),ite_eq_left e⟩
    · intro i e
      exact ⟨(h i).trans (ite_eq_right e),ite_eq_right e⟩
    exact fun l f => g l (mem_union_right _ f)
  have t (y : Config d N L) (e : ¬Sheet.keep ρ₀ y) : Sheet.fee S v y = 0 :=
    le_antisymm (not_lt.mp (mt (Sheet.fee_pos _ _ _).2.mp e)) (Sheet.fee_pos _ _ _).1
  rw [t _ k,t _ (mt (Sheet.keep_mirror ..).mp k),zero_div,zero_mul,zero_mul]

end Lens
end HH
