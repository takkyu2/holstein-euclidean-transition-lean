module

public import Holstein.AngularLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}

def Descend (i j : Infinity X) := ∀ x, i x = j x ∨
    (i x).1 = (false,false) ∧ (j x).1 = (false,true)
def Lowering (D : Op (Infinity X)) := ∀ i j, D i j ≠ 0 → Descend i j
def ClosedSlice {I : Type} (e : I → Infinity X) :=
  ∀ i j k, (∀ x, k x = e i x ∨ k x = e j x) → k ∈ Set.range e

def fullPower (D : Op (Infinity X)) : ℕ → Op (Infinity X)
  | 0 => 1
  | n+1 => of (fun i j => ∑' k, fullPower D n i k * D k j)

omit [Fintype X] [DecidableEq X] in
theorem middle (a : Descend i k) (b : Descend k j) (x : Site X) :
    k x = i x ∨ k x = j x := by
  rcases a x with h|h
  · exact Or.inl h.symm
  rcases b x with t|t
  · exact Or.inr t
  simp [h.2] at t

omit [Fintype X] [DecidableEq X] in
theorem chain (a : Descend i k) (b : Descend k j) : Descend i j := by
  intro x
  rcases middle a b x with e|e
  · simpa only [e] using b x
  simpa only [e] using a x

theorem bare_lowers (x : Site X) : Lowering (pairFull x) := by
  intro i j w
  simp only [pairFull,of_apply,unitM] at w
  split at w
  · rename_i h
    intro y
    by_cases d : y=x
    · subst y
      split at w
      · next t => exact Or.inr t
      simp at w
    exact Or.inl ((same_off_site i j x).mp h y d)
  exact (w rfl).elim

omit [DecidableEq X] in
theorem power_lowers (a : Lowering D) (n : ℕ) : Lowering (fullPower D n) := by
  induction n with
  | zero =>
    intro i j h
    by_cases e : i = j
    · subst j;exact fun _ => Or.inl rfl
    simp [fullPower,e] at h
  | succ n ih =>
    intro i j h
    rw [fullPower,of_apply] at h
    by_contra y
    apply h
    rw [tsum_eq_sum (s:=∅),sum_empty]
    intro k _
    by_contra v
    exact y (chain (ih _ _ (left_ne_zero_of_mul v)) (a _ _ (right_ne_zero_of_mul v)))

omit [DecidableEq X] in
theorem power_slice {I : Type} [Fintype I] [DecidableEq I] {e : I → Infinity X}
    (u : Function.Injective e) (w : ClosedSlice e) (a : Lowering D) (n : ℕ) :
    (fullPower D n).submatrix e e = (D.submatrix e e)^n := by
  induction n with
  | zero =>
    ext i j
    simp only [fullPower,pow_zero,submatrix_apply,Matrix.one_apply,u.eq_iff]
  | succ n ih =>
    rw [pow_succ,← ih]
    ext i j
    rw [submatrix_apply,fullPower,of_apply,Matrix.mul_apply,tsum_eq_sum (s:=univ.image e)]
    · rw [sum_image u.injOn];rfl
    intro k hk
    by_contra v
    have p := power_lowers a n _ _ (left_ne_zero_of_mul v)
    have q := a _ _ (right_ne_zero_of_mul v)
    obtain ⟨l,rfl⟩ := w i j k (middle p q)
    exact hk (mem_image_of_mem _ (mem_univ l))

omit [Fintype X] [DecidableEq X] in
theorem cut_closed (X : Type) (K : ℕ) : ClosedSlice (number (X:=X) (K:=K)) := by
  intro i j k h
  have d (x) : (k x).2 < K+1 := by
    rcases h x with e|e
    · rw [e];exact (i x).2.isLt
    rw [e];exact (j x).2.isLt
  exact ⟨fun x => ((k x).1,⟨(k x).2,d x⟩),rfl⟩

def ground (σ : Spins X) : Infinity X := number (atomGround 0 σ)

omit [Fintype X] [DecidableEq X] in
theorem ground_closed (X : Type) : ClosedSlice (ground (X:=X)) := by
  intro i j k h
  refine ⟨fun x => (k x).1.2,?_⟩
  funext x
  change ((false,(k x).1.2),0) = k x
  rcases h x with e|e <;> rw [e] <;> rfl

theorem compress_power (a : Lowering D) (n : ℕ) :
    source (fullPower D n) = (source D)^n :=
  power_slice (e:=ground) (number_inj.comp (atoms 0)) (ground_closed X) a n

theorem cut_power (a : Lowering D) (n K : ℕ) :
    sectionOp (fullPower D n) K = (sectionOp D K)^n :=
  power_slice number_inj (cut_closed X K) a n

end Phase
end HH
