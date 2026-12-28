module

public import Holstein.PushLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]

variable (p : Dist (V → S)) {A B : Finset V} {x y : V → S}

open scoped Classical

def paste (A : Finset V) (x y : V → S) : V → S := fun i => if i ∈ A then x i else y i

def splice (p q : Dist (V → S)) (A : Finset V) :=
  (p.twin q).push fun z => paste A z.1 z.2

omit [Fintype S] [Fintype V] in
theorem paste_in (A : Finset V) (x y : V → S) : Same A (paste A x y) x := by
  intro i hi; simp [paste,hi]

omit [Fintype S] in
theorem paste_out (A : Finset V) (x y : V → S) : Same Aᶜ (paste A x y) y := by
  intro i hi; simp [paste,mem_compl.mp hi]

omit [Fintype S] in
theorem paste_iff (A : Finset V) (x y u v : V → S) :
    paste A u v = paste A x y ↔ Same A x u ∧ Same Aᶜ y v := by
  constructor
  · intro e
    exact ⟨(paste_in A x y).symm.trans (e ▸ paste_in A u v),
      (paste_out A x y).symm.trans (e ▸ paste_out A u v)⟩
  · rintro ⟨a,b⟩
    funext i
    by_cases h : i ∈ A
    · simp [paste,h,a i h]
    · simp [paste,h,b i (mem_compl.mpr h)]

theorem splice_avg (q : Dist (V → S)) (A : Finset V) (f : (V → S) → ℝ) :
    (splice p q A).avg f = p.avg fun x => q.avg fun y => f (paste A x y) := by
  rw [splice,Dist.pushed,Dist.paired]

theorem splice_mass (q : Dist (V → S)) (A : Finset V) (x y : V → S) :
    (splice p q A).w (paste A x y) = cyl p A x * cyl q Aᶜ y := by
  change (p.twin q).prob (fun z => paste A z.1 z.2 = paste A x y) = _
  rw [Dist.prob,Dist.paired,cyl,cyl,Dist.prob,Dist.prob]
  simp only [Dist.avg,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [paste_iff]
  split_ifs <;> grind

theorem splice_entropy (q : Dist (V → S)) (A : Finset V) :
    info (splice p q A) univ = info p A + info q Aᶜ := by
  rw [info,splice_avg,info,info]
  have e : ∀ x, 0 < p.w x →
      q.avg (fun y => -log (cyl (splice p q A) univ (paste A x y))) =
        -log (cyl p A x) + info q Aᶜ := by
    intro x h
    rw [info,← q.const (-log (cyl p A x)),← q.add]
    apply q.eq
    intro y g
    rw [cyl_full,splice_mass,log_mul (cyl_pos p _ h).ne' (cyl_pos q _ g).ne',neg_add]
  rw [p.eq e,p.add,p.const]
  rfl

theorem splice_in (q : Dist (V → S)) {f : (V → S) → ℝ} (hi : ∀ x y, Same A x y → f x = f y) :
    (splice p q A).avg f = p.avg f := by
  rw [splice_avg]
  exact p.eq fun x _ => (q.eq (fun y _ => hi _ _ (paste_in A x y))).trans (q.const _)

theorem splice_out (q : Dist (V → S)) {f : (V → S) → ℝ} (hi : ∀ x y, Same Aᶜ x y → f x = f y) :
    (splice p q A).avg f = q.avg f := by
  rw [splice_avg]
  exact (p.eq fun x _ => q.eq (fun y _ => hi _ _ (paste_out A x y))).trans (p.const _)

end Wall
end HH
