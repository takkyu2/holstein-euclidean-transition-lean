module

public import Holstein.ReplicaNeat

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
variable (D : Book ρ₀) (z : V → Sew.Tag) (w : W → Sew.Tag)
variable (S : Trial ρ₀) (l : Bool) {n : ℕ} {B ε : ℝ} {g : E → V × V} {k : F → W × W}


structure Within (B : ℝ) (z : V → Sew.Tag) : Prop where
  tilt : ∀ i, ‖(z i).tilt‖ ≤ B
  angle : ∀ i, |(z i).angle| ≤ B

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem Within.both {z : V → Sew.Tag} {w : W → Sew.Tag} (a : Within B z) (b : Within B w) :
    Within B (Sum.elim z w) where
  tilt := Sum.rec a.tilt b.tilt
  angle := Sum.rec a.angle b.angle

theorem direct (hp : Uniform S n B ε) (i : 1 ≤ n) (v : Fintype.card V ≤ n)
    (e : Fintype.card E ≤ n) (a : Neat g) (b : Within B z) :
    ‖Sew.read S g z - (exp (price S.D g z) : ℝ)‖ < ε := by
  obtain ⟨f,h,d,c⟩ := orient a
  have j : Limited n f := fun t => ⟨⟨1,by omega⟩,by simpa using (h t).2.1⟩
  have u := hp v e f d j (routes S.m h) (Sew.Tag.color ∘ z) (Sew.Tag.tilt ∘ z)
    (Sew.Tag.angle ∘ z) (Sew.Tag.selected S.m ∘ z) b.tilt b.angle
  rw [Relay.ideal,normal S.D z h,← direct_read S h] at u
  rw [read_name S (Equiv.refl V) (Equiv.refl E) z c,same_cost _ _ c]
  exact u

theorem duet_close (hp : Uniform S n B ε) (i : 1 ≤ n)
    (v : Fintype.card V + Fintype.card W ≤ n)
    (e : Fintype.card E + Fintype.card F + Fintype.card V * Fintype.card W ≤ n)
    (f : Fintype.card G ≤ n) (a : Neat g) (b : Neat k) (s : Within B z) (t : Within B w) :
    ‖duet S l l g k p q z w -
      (exp (price S.D g z + price S.D k w + echoPrice S.D p q z w) : ℝ)‖ < ε := by
  obtain ⟨g',h,d,c⟩ := orient a
  obtain ⟨k',r,j,m⟩ := orient b
  have y := s.both t
  have u := hp (V:=V ⊕ W) (E:=(E ⊕ F) ⊕ (V × W)) (by simpa using v) (by simpa using e)
    _ (separate d j (copies p q)) (small p q h r i f) (path S.m (ordered h r) l (copies p q))
    (Sew.Tag.color ∘ Sum.elim z w) (Sew.Tag.tilt ∘ Sum.elim z w)
    (Sew.Tag.angle ∘ Sum.elim z w) (Sew.Tag.selected S.m ∘ Sum.elim z w) y.tilt y.angle
  rw [doubled p q S.D z w h r,← raw_duet p q h r S l z w] at u
  rw [Join.rename S g k p q l l z w (Equiv.refl V) (Equiv.refl W)
    (Equiv.refl E) (Equiv.refl F) (Equiv.refl G) (x:=p) (y:=q) c m (fun _ => rfl) (fun _ => rfl),
    same_cost _ _ c,same_cost _ _ m]
  exact u

end Replica
end HH
