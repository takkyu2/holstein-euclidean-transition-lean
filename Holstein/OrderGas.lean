module

public import Holstein.Collared

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net


theorem peel (A : Finset V) : ∃ o : V → Finset V, ∀ w, G.Light w →
    (∑ i ∈ A, price w i (o i)) = log (partition w A) := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅,fun _ h => by simp [partition,h.vac]⟩
  | @insert i A p ih =>
    obtain ⟨o,t⟩ := ih
    refine ⟨Function.update o i (insert i A),fun w h => ?_⟩
    rw [sum_insert p,Function.update_self]
    have k (j : V) (w' : j ∈ A) :
        Function.update o i (insert i A) j = o j :=
      Function.update_of_ne (fun e : j = i => p (e ▸ w')) _ _
    rw [sum_congr rfl (fun j (u : j ∈ A) => congrArg (price w j) (k j u)),t w h,price,ratio,
      erase_insert p,log_div (G.healthy h _).1.ne' (G.healthy h _).1.ne',sub_add_cancel]

def order : V → Finset V := (G.peel univ).choose

theorem series {w : Finset V → ℝ} (h : G.Light w) :
    ∑ i, price w i (G.order i) = log (partition w univ) :=
  (G.peel univ).choose_spec _ h

end Net

end Gas
end HH
