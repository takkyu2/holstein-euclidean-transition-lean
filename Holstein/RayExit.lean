module

public import Holstein.Enclose

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {B E : Finset (V × V)} {i j : V} {e e' : V × V}
open scoped Classical

variable {f : V → V} {o t r : V}

def Lane (D : Finset V) (t r : V) :=
  t ∈ M.dirs ∧ r ∈ M.dirs ∧ (∀ i : V, ∃ n : ℕ, i+n • t ∉ D) ∧
  (∀ i : V, ∃ n : ℕ, i+n • r ∉ D) ∧
  ∀ i : V, ∀ n m k l : ℕ, i+n • t + k • r = i+m • t + l • r → i+n • t = i+m • t

def Good (D : Finset V) := M.Solid D ∧ M.Thin D ∧ ∃ t r, M.Lane D t r

omit [Fintype V] [DecidableEq V] in
theorem shorten (z : M.Lane D t r) (g : A ⊆ D) : M.Lane A t r :=
  ⟨z.1,z.2.1,fun i => (z.2.2.1 i).imp fun _ h a => h (g a),
    fun i => (z.2.2.2.1 i).imp fun _ h a => h (g a),z.2.2.2.2⟩

omit [Fintype V] [DecidableEq V] in
theorem thinner (z : M.Thin D) (g : A ⊆ D) : M.Thin A :=
  fun _ h => (z _ h).imp fun _ l n a => l n (g a)

theorem first_crossing (u : t ∈ M.dirs) (x : V) (b : f x ≠ o)
    (h : ∀ j, f j ≠ o → M.freeSite D j) (z : ∃ n : ℕ, x+n • t ∉ D) :
    ∃ n : ℕ, (x+n • t,t) ∈ M.seam f ∧ f (x+(n+1) • t) = o ∧ ∀ m ≤ n, f (x+m • t) ≠ o := by
  have e : ∃ n : ℕ, f (x+n • t) = o :=
    z.imp fun n k => not_not.mp fun v => k (h _ v).1
  have p : Nat.find e ≠ 0 := fun k => by simpa [k,b] using Nat.find_spec e
  let n := Nat.find e - 1
  have d : n+1 = Nat.find e := by unfold n;omega
  have j : ∀ m ≤ n, f (x+m • t) ≠ o := fun _ a => Nat.find_min e (by omega)
  refine ⟨n,mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,u⟩,?_⟩,by rw [d]; exact Nat.find_spec e,j⟩
  have v := Nat.find_spec e
  rw [← d,succ_nsmul,← add_assoc] at v
  exact fun g => j n le_rfl (g.trans v)

omit [Fintype V] [DecidableEq V] in
theorem no_repeat {x : V} {n : ℕ}
    (q : ∀ m ≤ n, f (x+m • t) ≠ f (x+(n+1) • t)) {k l : ℕ}
    (g : k < l) (j : l ≤ n) (h : x+k • t = x+l • t) : False := by
  let m := n+1-l
  have w : l+m=n+1 := by unfold m;omega
  have b : x+(k+m) • t = x+(n+1) • t := by
    rw [← w,add_nsmul,← add_assoc,h,add_assoc,← add_nsmul]
  exact q (k+m) (by omega) (congrArg f b)

end Model

end Wall
end HH
