module

public import Holstein.SheetGibbs

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
variable (p : Panel d N L a S v)


open Wall.Model

def modelCost (f : Tri.Spin N → Tri.Spin N → ℝ) (n : ∀ i j, 0 ≤ f i j)
    (E : Config d N L → ℝ) (z : ℝ) : Model (Sites d L) (Tri.Spin N) where
  dirs := axes d L
  col := Prod.fst
  site x := z*Wall.Model.signal (x 0).1 + E x
  cost := f
  nonneg := n

variable {f : Tri.Spin N → Tri.Spin N → ℝ} {n : ∀ i j, 0 ≤ f i j}

omit [NeZero N] [NeZero S.m] in
theorem check_collar (p : Panel d N L a S v) (z : ℝ) :
    (modelCost f n p.logF z).collar 1 := by
  intro D x y h
  have g : ∑ i ∈ D, z*Wall.Model.signal (x i).1 = ∑ i ∈ D, z*Wall.Model.signal (y i).1 :=
    sum_congr rfl fun i hi => by rw [h i hi]
  simp only [bodies,modelCost,shiftSite,add_zero,sum_add_distrib,one_mul,g,add_assoc]
  exact add_le_add le_rfl (p.border D x y h)

omit [NeZero N] [NeZero S.m] in
theorem check_control (p : Panel d N L a S v) (z : ℝ) {K : ℝ}
    (c : ∀ i j, f (Tri.turn N i) (Tri.turn N j) = f i j)
    (e : ∀ b i j, f i j + f (Tri.turn N i) j ≤
      2 * (quarter K b + 32*S.D.c * ((modelCost f n p.logF z).miss b i +
        (modelCost f n p.logF z).miss b j))) :
    (modelCost f n p.logF z).Control K (32*S.D.c) 1 (Tri.turn N) := by
  refine ⟨check_collar p z,by linarith [p.cold],fun i => by simp [Tri.turn],fun _ => rfl,
    fun x => ?_,c,e⟩
  simp only [modelCost,p.half]
  rfl

omit [NeZero S.m] in
theorem agree (p : Panel d N L a S v) (M : Model (Sites d L) (Tri.Spin N))
    (u : M.dirs = axes d L) (q : M.col = Prod.fst) {K : ℝ}
    (c : M.Control K (32*S.D.c) 1 (Tri.turn N))
    (s : M.Strong K (32*S.D.c) (tolerance S.D.c) 1 (S.D.c/10))
    (i j : Sites d L) :
    (boltz (M.energy univ) (fun _ => True) (available d N L)).prob
      (fun x => (x i).1 ≠ (x j).1) ≤ tolerance S.D.c := by
  have y : Function.Surjective M.col := fun b => ⟨(b,false,0),by rw [q]⟩
  simpa only [q,tolerance] using M.periodic_agree u p.lo p.hi y c s (by linarith [p.cold])
    le_rfl (by linarith [(Tri.allowed p.cold).2]) (available d N L) i j

end Sheet
end HH
