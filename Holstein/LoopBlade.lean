module

public import Holstein.LoopHomotopy

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

abbrev Chain (d L : ℕ) (M : Type) := Fin d → Sites d L → M
abbrev Tile (d L : ℕ) (M : Type) := Fin d → Chain d L M
def Gd (f : Sites d L → M) : Chain d L M := fun i => D i f
def C (u : Chain d L M) : Tile d L M := fun i j => D j (u i) - D i (u j)
structure Closed (q : Tile d L M) : Prop where
  zero : ∀ i, q i i = 0
  rev : ∀ i j, q j i = -q i j
  cycle : ∀ i j k, D k (q i j) = D j (q i k) - D i (q j k)

theorem D_sub (i : Fin d) (f g : Sites d L → M) :
    D i (f-g) = D i f - D i g := by
  funext x; simp only [D,Pi.sub_apply];abel

theorem D_neg (i : Fin d) (f : Sites d L → M) :
    D i (-f) = -D i f := by
  funext x; simp only [D,Pi.neg_apply];abel

theorem C_grad (f : Sites d L → M) : C (Gd f) = 0 := by
  funext i j
  rw [C,Gd,Gd,D_comm,sub_self];rfl

theorem C_closed (u : Chain d L M) : Closed (C u) := by
  constructor
  · intro i;rw [C,sub_self]
  · intro i j; rw [C,C,neg_sub]
  intro i j k
  simp only [C,D_sub]
  rw [D_comm k j,D_comm k i,D_comm i j];abel

theorem C_sub (u v : Chain d L M) : C (u-v) = C u-C v := by
  funext i j
  simp only [C,D_sub,Pi.sub_apply];abel

theorem Closed.sub {p q : Tile d L M} (hp : Closed p) (hq : Closed q) :
    Closed (p-q) := by
  constructor
  · intro i; simp [hp.zero,hq.zero]
  · intro i j; simp only [Pi.sub_apply,hp.rev i j,hq.rev i j];abel
  intro i j k
  simp only [Pi.sub_apply,D_sub,hp.cycle i j k,hq.cycle i j k];abel

end Loop
end HH
