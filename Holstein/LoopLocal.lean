module

public import Holstein.LoopChart
public import Holstein.LoopPlane

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

def wraps (z : Sites d L) (r : ℕ) (q : Tile d L M) :=
  ∀ i j x, r < sep x z → q i j x = 0

def piece (z : Sites d L) (r : ℕ) (q : Tile d L M) :=
  spanOut (upper z r) (order d) q

theorem covers (w : Closed q) (s : wraps z r q) (b : 2*r+1 < L) :
    Local (upper z r) (2*r+1) q :=
  ⟨w,by omega,b,fun i j x h => s i j x (lt_of_not_ge fun t => h ((end_ball b).mpr t))⟩

theorem piece_support (w : Closed q) (s : wraps z r q) (b : 2*r+1 < L) (i : Fin d)
    (h : r < sep x z) : piece z r q i x = 0 :=
  (covers w s b).support _ i x (fun t => h.not_ge ((end_ball b).mp t))

theorem piece_exact (p : 2 ≤ d) (w : Closed q) (s : wraps z r q) (b : 2*r+1 < L)
    (z₀ : d = 2 → ∀ i j, net (q i j) = 0) : C (piece z r q) = q := by
  by_cases h : d = 2
  · subst d;exact sweep_two w (z₀ rfl _ _)
  rw [piece,order,dite_eq_right h]
  exact (covers w s b).solve (by omega)

theorem local_net (p : 3 ≤ d) (w : Closed q) (s : wraps z r q) (b : 2*r+1 < L)
    (i j : Fin d) : net (q i j) = 0 := by
  have e := piece_exact (by omega) w s b (fun e => by omega)
  rw [← e,net_C]

end Loop
end HH
