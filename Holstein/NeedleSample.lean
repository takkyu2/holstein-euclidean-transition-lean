module

public import Holstein.NeedleFlag
public import Holstein.OppositeDecay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

open scoped Classical
open Period Tri Wall Web
variable {d N L : ℕ} [NeZero L] (S : Run) {w : ℝ} (v : ℝ) {b : d ≤ 3}
    {A : Finset (Sites d L)} {x : Config d N L} {q r : Roads d L → ℂ}
    {φ : Sites d L → Bool}
variable (P : ℝ)


def tilt (P : ℝ) (q : Roads d L → ℂ) (t : Sample d N L) : ℂ :=
  (exp (plain S.D.meet v t.1 - P) : ℂ) * Net.token dust (mob (marks S t.1 v q)) t.2

theorem alter (k : w ≤ 0)
    (g : Web.ConstantOn (grid b L).stars (troubled w x ∪ A) φ)
    (e : ∀ i, (streets d L i).1 ∈ A →
      r i = if φ (streets d L i).1 then -q i else q i) :
    tilt S v P r (invert φ x,A) = tilt S v P q (x,A) := by
  dsimp only [tilt,Net.token,Net.totalC]
  rw [plain_invert S.D.meet k v g]
  refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun C h => ?_))
  unfold Net.amplify
  refine congrArg (· / _) (mob_eq fun B a => ?_)
  have t := a.trans (mem_powerset.mp h)
  exact invert_marks S v
    (fun j u => g j (union_subset_union (Subset.refl _) t u)) (fun i u => e i (t u))

def patchAt (b : d ≤ 3) (w : ℝ) (i j : Sites d L) (t : Sample d N L) : Sample d N L :=
  (invert (fun l => groupAt b w j t l && !(groupAt b w j t i)) t.1,t.2)

theorem patch_twice (b : d ≤ 3) (w : ℝ) (i j : Sites d L) :
    Function.Involutive (patchAt (N:=N) b w i j) := by
  intro t
  have r : groupAt b w j (patchAt b w i j t) = groupAt b w j t := by
    have f (φ) : troubled w (invert φ t.1) = troubled w t.1 := by
      ext l
      rw [troubled,troubled,mem_filter,mem_filter,inv_color]
    simp only [groupAt,patchAt,f]
  rw [patchAt,r]
  refine Prod.ext ?_ rfl
  funext a
  simp only [patchAt,invert]
  split
  · exact Tri.twice _
  rfl

def flipAt (b : d ≤ 3) (w : ℝ) (i j : Sites d L) : Equiv.Perm (Sample d N L) where
  toFun := patchAt b w i j
  invFun := patchAt b w i j
  left_inv := patch_twice _ _ _ _
  right_inv := patch_twice _ _ _ _

theorem stay_put {i j} (t : Sample d N L) (u : onNet b w i j t) :
    flipAt b w i j t = t := by
  have f : groupAt b w j t i = true := decide_eq_true u
  refine Prod.ext ?_ rfl
  funext a
  change (patchAt b w i j t).1 a = _
  simp [patchAt,invert,f]

end Needle
end HH
