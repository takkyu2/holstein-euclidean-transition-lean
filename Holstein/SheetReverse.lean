module

public import Holstein.SheetPacket

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
open Bundle Join Replica Needle Product
open scoped Classical
variable (p : Panel d N L false S v)
    {A : Finset (Sites d L)} {x : Config d N L} {q r : Roads d L → ℂ}
    {φ : Sites d L → Bool}


omit [NeZero S.m] in
theorem fee_invert
    (g : Web.ConstantOn (grid p.hi L).stars (troubled (-1) x ∪ A) φ) :
    fee S v (invert φ x) = fee S v x := by
  rcases choice p with rfl|rfl
  · obtain ⟨l,_,e⟩ := (show Atlas.Bias d false S.D from p.view.choice)
    rw [wide_fee p e,wide_fee p e,plain_invert S.D.meet (by norm_num : (-1:ℝ) ≤ 0) _ g]
  exact plane_free (fun i => inv_color _ _ i) _

theorem alter
    (g : Web.ConstantOn (grid p.hi L).stars (troubled (-1) x ∪ A) φ)
    (e : ∀ i, (streets d L i).1 ∈ A →
      r i = if φ (streets d L i).1 then -q i else q i) :
    packet S v r (invert φ x,A) = packet S v q (x,A) := by
  dsimp only [packet,Net.token,Net.totalC]
  rw [fee_invert p g]
  refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun C h => ?_))
  unfold Net.amplify
  refine congrArg (· / _) (mob_eq fun B a => ?_)
  have t := a.trans (mem_powerset.mp h)
  exact invert_marks S v
    (fun j u => g j (union_subset_union (Subset.refl _) t u)) (fun i u => e i (t u))

theorem crossing (i j : Roads d L) (s : ℂ)
    (t : Sample d N L) (n : ¬ onNet p.hi (-1) i.1 j.1 t) :
    packet S v (route s (Needle.probe i j true)) (Needle.flipAt p.hi (-1) i.1 j.1 t) =
      packet S v (route s (Needle.probe i j false)) t := by
  have f : groupAt p.hi (-1) j.1 t i.1 = false := decide_eq_false n
  have a : groupAt p.hi (-1) j.1 t j.1 = true := decide_eq_true (stay _ _ _)
  refine alter p (φ:=fun l => groupAt p.hi (-1) j.1 t l && !(groupAt p.hi (-1) j.1 t i.1))
    ?_ ?_
  · intro x u y g z r
    dsimp only
    rw [show groupAt p.hi (-1) j.1 t y = groupAt p.hi (-1) j.1 t z from flag_on _ _ _ _ u _ g _ r]
  intro l _
  have d : i ≠ j := fun e => n (by rw [e];exact stay _ _ _)
  by_cases p' : l = i
  · simp [route,Needle.probe,Needle.dot,p',d,streets,f]
  by_cases r : l = j
  · simp [route,Needle.probe,Needle.dot,r,d.symm,streets,f,a,sign]
  simp [route,Needle.probe,Needle.dot,p',r]

end Sheet
end HH
