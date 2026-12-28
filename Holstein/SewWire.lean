module

public import Holstein.SewRead
public import Holstein.SewOrdinary

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}
variable {E F : Type} [Fintype E] [Fintype F]


def pullArcs (e : V ≃ W) (d : E ≃ F) (g : F → Arc W) (i : E) : Arc V :=
  ⟨e.symm (g (d i)).src, e.symm (g (d i)).dst,
    e.symm.injective.ne (g (d i)).diff, (g (d i)).direct,(g (d i)).amp⟩

def ties (m : ℕ) (e : V ≃ W) (d : E ≃ F) : Bonds V E m ≃ Bonds W F m :=
  Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.prodCongr d (Equiv.refl _))

def pins (e : X ≃ W) (u : Transition.Link X) (v : Transition.Link W) :=
  e u.x = v.x ∧ e u.y = v.y ∧ u.normal = v.normal ∧ u.scale = v.scale

omit [DecidableEq W] [DecidableEq V] [Fintype V] [Fintype W] [Fintype E] [Fintype F] in
theorem same_wire (m : ℕ) (e : V ≃ W) (d : E ≃ F) (g : F → Arc W) (i : Bonds V E m) :
    pins (names m e) (Relay.wire m (pullArcs e d g) i) (Relay.wire m g (ties m e d i)) := by
  rcases i with ⟨v,s⟩|⟨i,b,j⟩ <;>
    simp [pins,names,ties,Relay.wire,inside,Relay.crossing,pullArcs]

def adapt {e : X ≃ W} {u : Transition.Link X} {v : Transition.Link W}
    (a : pins e u v) (r : Route v) : Route u where
  hand := r.hand
  tail := r.tail ∘ e
  dropX := by simp [a.1,r.dropX]
  dropY := by simp [a.2.1,r.dropY]

theorem at_wire {e : X ≃ W} {u : Transition.Link X} {v : Transition.Link W}
    (a : pins e u v) (r : Route v) (K : ℕ) :
    rel (change e) (localHop K v r) = localHop K u (adapt a r) := by
  have b (w : Transition.Link W) (p : Route w) :
      localHop K w p = w.scale • (Transition.place w (core K w.normal p.hand) *
        trail K p.tail) := rfl
  rw [b,rel_scale,rel_mul,change_trail]
  simp only [localHop,core,place_series,connect,tensor_link,rel_sum,rel_mul,← a.1,← a.2.1,
    ← a.2.2.1,← a.2.2.2,change_slot]
  rfl

end Sew
end HH
