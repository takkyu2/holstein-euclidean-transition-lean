module

public import Holstein.HotFlow
public import Holstein.SpinModel

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

abbrev Tag (K : ℕ) := Bool × Ph K
abbrev Tags (X : Type) (K : ℕ) := Conf X (Tag K)
def price {K : ℕ} (a : Tag K) := a.2.val + (if a.1 then (1:ℝ)/2 else 0)
def empty (K : ℕ) : Tag K := (false,0)
def floorTag (X : Type) (K : ℕ) : Tags X K := fun _ => empty K

variable {X : Type} {K : ℕ}

def fillIn (a : Tags X K) (σ : Spins X) : Basis X K :=
  fun i => (((a i).1, σ i),(a i).2)
def code (s : Basis X K) : Tags X K := fun i => ((s i).1.1,(s i).2)
def arrows (s : Basis X K) : Spins X := fun i => (s i).1.2

def tagEquiv (X : Type) (K : ℕ) : Tags X K × Spins X ≃ Basis X K where
  toFun z := fillIn z.1 z.2
  invFun s := (code s,arrows s)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem filling (a : Tags X K) : Function.Injective (fillIn a) :=
  Function.LeftInverse.injective (g:=arrows) fun _ => rfl

theorem atoms (K : ℕ) : Function.Injective (atomGround (X:=X) K) := filling (floorTag X K)

theorem nonnegative (a : Tag K) : 0 ≤ price a := by
  unfold price
  split <;> positivity

theorem expensive {a : Tag K} (h : a ≠ empty K) : 1 ≤ 2 * price a := by
  rcases a with ⟨p,i⟩
  cases p
  · have q : i ≠ 0 := fun e => h (by rw [e]; rfl)
    have r : 1 ≤ (i.val:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun g => q (Fin.ext g))
    simp [price]
    linarith
  · simp [price]
    linarith [Nat.cast_nonneg (α:=ℝ) i.val]

variable [Fintype X] [DecidableEq X]

def priceAll (a : Tags X K) := ∑ i, price (a i)

omit [DecidableEq X] in
theorem all_nonneg (a : Tags X K) : 0 ≤ priceAll a := sum_nonneg fun _ _ => nonnegative _

omit [DecidableEq X] in
theorem floor_price : priceAll (floorTag X K) = 0 := by simp [priceAll,price,floorTag,empty]

omit [DecidableEq X] in
theorem atom_price (a : Tags X K) (σ : Spins X) : energy (fillIn a σ) = priceAll a := rfl

omit [Fintype X] in
theorem put_filled (e : Edge X) (a : Tags X K) (σ τ : Spins X) :
    put e (fillIn a σ) (view e (fillIn a τ)) = fillIn a (put e σ (view e τ)) := by
  funext z
  by_cases h : z = right e
  · subst z
    simp [put,view,fillIn]
  by_cases k : z = left e
  · subst z
    simp [put,view,left,right,fillIn]
  simp [put,h,k,fillIn]

theorem stable_codes (e : Edge X) {s r : Basis X K} (p : bond e (gain K) s r ≠ 0) :
    code s = code r := by
  obtain ⟨q,h⟩ := bond_ne p
  rw [gain_entry] at h
  have a := good_vac (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have b := good_vac (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  funext i
  by_cases x : i = left e
  · subst i
    have u : s (left e) = vac (s (left e)).1.2 := congrArg Prod.fst a
    have v : r (left e) = vac (r (left e)).1.2 := congrArg Prod.fst b
    simp only [code]
    rw [u,v]
    rfl
  by_cases y : i = right e
  · subst i
    have u : s (right e) = vac (s (right e)).1.2 := congrArg Prod.snd a
    have v : r (right e) = vac (r (right e)).1.2 := congrArg Prod.snd b
    simp only [code]
    rw [u,v]
    rfl
  have v := congrFun q i
  rw [put,Function.update_of_ne y,Function.update_of_ne x] at v
  simp [code,v]

theorem diagonal_codes (w : Edge X → ℝ) (s h : ℝ) {i j : Basis X K}
    (g : code i ≠ code j) : flow K w s h 0 i j = 0 := by
  have n : i ≠ j := fun r => g (congrArg code r)
  have a (e : Edge X) : bond e (gain K) i j = 0 :=
    by_contra fun p => g (stable_codes e p)
  simp [flow,bonus,Matrix.sum_apply,n,a]

end Flow
end HH
