module

public import Holstein.SheetIsing

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {v : ℝ}
    {S : Trial (some false)} [NeZero S.m]
    (p : Panel d N L false S v)


open Wall.Model

omit [NeZero S.m] [NeZero N] in
theorem ising_strong (p : Panel d N L false S v) (u : ℝ) :
    (Ising p u).Strong 0 (32*S.D.c) (tolerance S.D.c) 1 (S.D.c/10) := by
  intro i j e
  have y := mul_le_mul_of_nonneg_left (Tri.allowed p.cold).2
    (show 0 ≤ 32*S.D.c by linarith [p.cold])
  change i.1 ≠ j.1 at e
  change _ ≤ energyI S.D i j
  rw [energyI,ite_eq_right e]
  simp only [Wall.Model.tax,quarter,ite_self]
  linarith [priceI S.D,p.cold]

def pedestal (D : Book (some false)) := Cell.edgeC Δ D.c (zc D.x D.y) (wc D.x D.y)

omit [NeZero N] in
theorem evaluateI (D : Book (some false)) (i j : Tri.Spin N)
    (x : i.1 ≠ .sc) (y : j.1 ≠ .sc) :
    energyI D i j = pedestal D - roadW D i j := by
  unfold energyI pedestal roadW Bridge.leading
  cases a : i.1 <;> cases b : j.1 <;> simp [a,b,Port.face] at x y ⊢ <;>
    unfold costI Cell.edgeC <;> ring

omit [NeZero S.m] [NeZero N] in
theorem ising_edges (p : Panel d N L false S v) (x : Config d N L)
    (h : keep (some false) x) (u : ℝ) :
    (∑ e ∈ (Ising p u).inner univ, (Ising p u).expense x e) =
      size (Roads d L) * pedestal S.D - totalW S.D x := by
  have k : Function.Injective (fun i : Fin d => (Z8.delta i true : Sites d L)) :=
    fun _ _ e => (Z8.delta_inj p.sizeL e).1
  rw [full_inner,links,sum_product]
  change (∑ i, ∑ j ∈ axes d L, (Ising p u).expense x (i,j)) = _
  simp_rw [axes,sum_image k.injOn]
  rw [← Fintype.sum_prod_type (fun e : Roads d L =>
    (Ising p u).expense x (e.1,Z8.delta e.2 true)),totalW]
  have c : size (Roads d L) * pedestal S.D = ∑ _ : Roads d L, pedestal S.D := by
    rw [sum_const,nsmul_eq_mul,card_univ];rfl
  rw [c,← sum_sub_distrib]
  have n (i : Sites d L) : (x i).1 ≠ .sc := (h i).resolve_left (by decide)
  exact sum_congr rfl fun _ _ => evaluateI S.D _ _ (n _) (n _)

end Sheet
end HH
