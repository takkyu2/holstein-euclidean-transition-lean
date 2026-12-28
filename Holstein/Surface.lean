module

public import Holstein.TailBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical

variable {r : Equiv.Perm S} {κ : ℝ} {y : V → S} {J : V} {k : ℕ}

open Phase

theorem counted_bound (s : M.Spans) (degree : M.dirs.card ≤ 3) (d : M.Good D)
    (h : M.Control K R η r) (w' : M.Balanced δ w) (s' : M.Strong K R δ η κ)
    (g : 12000 ≤ κ) (u : exp (-(κ/2)) ≤ δ) (p : M.Previous D δ) {i : V} (j : i ∈ D)
    (a : Color) (y : V → S) (t : V) (l : 1 ≤ k) :
    normZ (M.energy univ) (M.Counted D a y i t k) ≤
      (δ*normZ (M.energy univ) (M.Pinned D a y))*((1:ℝ)/2)^k := by
  let Z := normZ (M.energy univ) (M.Pinned D a y)
  have v : 0 ≤ Z := normZ_nn ..
  have b : 0 ≤ δ := (exp_pos _).le.trans u
  have z : ((M.catalog i t k).card:ℝ) ≤ (k:ℝ)*9*1404^(2*(k-1)) := by
    exact_mod_cast M.catalog_bound degree i t k
  refine (normZ_union _ (M.catalog i t k) (M.Spotted D a y i k) (fun _ j => j)).trans ?_
  refine (sum_le_sum fun T _ => M.spot_bound s d h w' s' b p j a y k T).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_right_comm δ]
  have b' := (mul_le_mul_of_nonneg_right z (exp_pos _).le).trans
    ((pay_walk l g).trans (mul_le_mul_of_nonneg_right u (by positivity)))
  exact mul_le_mul_of_nonneg_right b' v

theorem step (s : M.Spans) (degree : M.dirs.card ≤ 3) (d : M.Good D)
    (h : M.Control K R η r) (w' : M.Balanced δ w) (s' : M.Strong K R δ η κ)
    (g : 12000 ≤ κ) (u : exp (-(κ/2)) ≤ δ) (p : M.Previous D δ) :
    M.Limited D δ := by
  obtain ⟨t,r,z⟩ := d.2.2
  intro a y e i j
  rw [subevent]
  refine (normZ_union _ (Icc 1 M.links.card) (M.Counted D a y i t)
    (fun _ v => M.found s d.1 d.2.1 z j v.1 v.2)).trans ?_
  refine (sum_le_sum fun k hk => M.counted_bound s degree d h w' s' g u p j a y t
    (mem_Icc.mp hk).1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg ((exp_pos _).le.trans u) (normZ_nn ..))
    (half_sum _)

theorem peierls (s : M.Spans) (degree : M.dirs.card ≤ 3)
    (h : M.Control K R η r) (w' : M.Balanced δ w) (s' : M.Strong K R δ η κ)
    (g : 12000 ≤ κ) (u : exp (-(κ/2)) ≤ δ) (D : Finset V) (d : M.Good D) :
    M.Limited D δ := by
  induction n : D.card using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    exact M.step s degree d h w' s' g u
      (fun A l e => ih A.card (by omega) A e rfl)

end Model

end Wall
end HH
