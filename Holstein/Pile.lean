module

public import Holstein.ChangeSign

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Twist


abbrev Pile (B X : Type) (K : ℕ) := B → Basis X K

variable {B X Y : Type} {K : ℕ} (E : B × X ↪ Y)

def place : B × Site X ↪ Site Y where
  toFun i := (i.2.1,E (i.1,i.2.2))
  inj' := by
    rintro ⟨b,a,x⟩ ⟨c,d,y⟩ h
    simpa [and_left_comm] using h

def edge (b : B) (e : Edge X) : Edge Y := (E (b,e.1), E (b,e.2))

def fill (s : Pile B X K) : Basis Y K :=
  Function.extend (place E) (fun i => s i.1 i.2) (fun _ => vac false)

theorem at_place (s : Pile B X K) (i : B × Site X) :
    fill E s (place E i) = s i.1 i.2 :=
  (place E).injective.extend_apply _ _ _

theorem outside (s : Pile B X K) (i : Site Y) (h : i ∉ Set.range (place E)) :
    fill E s i = vac false := Function.extend_apply' _ _ _ h

theorem fill_inj : Function.Injective (fill (K:=K) E) := by
  intro s t e
  funext b x
  simpa only [at_place] using congrFun e (place E (b,x))

def bits (s : Pile B X K) (i : B × Site X) : Bool := (s i.1 i.2).1.1

variable [Fintype B] [Fintype X] [Fintype Y] [DecidableEq B]

def earlier (i j : B × Site X) :=
  if i.1 = j.1 then before i.2 j.2 else decide (rank i.1 < rank j.1)

def cross (i j : B × Site X) : ℝ :=
  sign (before (place E j) (place E i)) * sign (earlier j i)

theorem earlier_opposite {i j : B × Site X} (n : i ≠ j) :
    sign (earlier i j) = -sign (earlier j i) := by
  rcases i with ⟨b,x⟩
  rcases j with ⟨c,y⟩
  by_cases h : b = c
  · subst b
    simp only [earlier,ite_true]
    exact before_opposite (by simpa using n)
  · have ne := r_inj.ne h
    rcases lt_or_gt_of_ne ne with q|q
    · simp [earlier,h,Ne.symm h,q,not_lt_of_ge q.le,sign]
    · simp [earlier,h,Ne.symm h,q,not_lt_of_ge q.le,sign]

theorem symm (i j : B × Site X) : cross E i j = cross E j i := by
  by_cases n : i = j
  · rw [n]
  rw [cross,cross,before_opposite ((place E).injective.ne (Ne.symm n)),earlier_opposite (Ne.symm n),
    neg_mul_neg]

theorem diag (i : B × Site X) : cross E i i = 1 := by simp [cross,earlier,sign]

theorem square (i j : B × Site X) : cross E i j * cross E i j = 1 := by
  rw [← sq,cross,mul_pow,sign_sq,sign_sq,one_mul]

theorem aligned (b : B) (e : Edge X) :
    cross E (b,left e) (b,right e) = 1 := by
  simp [cross,earlier,before,left,right,place,sign]

def phase (s : Pile B X K) := gauge (cross E) (bits s)

theorem phase_sq (s : Pile B X K) : phase E s * phase E s = 1 := gauge_sq (square E) _

theorem cross_ite (a b : Bool) : (if a then sign b else 1) = if b then sign a else 1 := by
  cases a <;> cases b <;> simp [sign]

omit [DecidableEq B] in
theorem old_prefix (s : Pile B X K) (i : B × Site X) :
    prefixSign (place E i) (labels (fill E s)) =
    ∏ j, if bits s j then sign (before (place E j) (place E i)) else 1 := by
  symm
  apply Fintype.prod_of_injective (place E) (place E).injective
  · intro j h
    simp [labels,outside E s j h,vac,sign]
  · intro j
    simp only [labels,at_place,bits]
    exact cross_ite _ _

def from_block (s : Pile B X K) (b : B) :=
  ∏ i, if bits s i then sign (decide (rank i.1 < rank b)) else 1

omit [Fintype Y] [DecidableEq B] in
theorem from_sq (s : Pile B X K) (b : B) : from_block s b * from_block s b = 1 := by
  rw [from_block,← prod_mul_distrib]
  exact prod_eq_one fun i _ => by split <;> simp

omit [Fintype Y] in
theorem in_prefix (s : Pile B X K) (b : B) (x : Site X) :
    (∏ i, if bits s i then sign (earlier i (b,x)) else 1) =
      prefixSign x (labels (s b)) * from_block s b := by
  rw [prefixSign,← Fintype.prod_ite_eq' b
    (fun a => (∏ y, if before y x then sign (labels (s a) y).1 else 1)) (M:=ℝ)]
  rw [from_block,Fintype.prod_prod_type,Fintype.prod_prod_type,← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  by_cases h : a = b
  · subst a
    simp only [ite_true,earlier,lt_self_iff_false,decide_false,sign, Bool.false_eq_true,
      ite_false,ite_self,prod_const_one,mul_one]
    refine prod_congr rfl fun y _ => ?_
    simp only [bits,labels]
    exact cross_ite _ _
  · simp [earlier,h]

theorem quotient (s : Pile B X K) (b : B) (x : Site X) :
    row (cross E) (bits s) (b,x) =
      prefixSign (place E (b,x)) (labels (fill E s)) *
        (prefixSign x (labels (s b)) * from_block s b) := by
  rw [old_prefix,← in_prefix,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases e : bits s i <;> simp [cross]

end Twist
end HH
