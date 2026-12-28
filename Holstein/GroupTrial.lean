module

public import Holstein.SpinAxis

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def productFrame (X : Type) [Fintype X] (U : Op Bool) : Op (GroupState X) :=
  of fun i => pureVec (fun x => U (i x))
def groupAv (A : Cell.Spin) (U : Op Bool) (B : Op (GroupState X)) :=
  ∑ i, toss (Cell.len A) i * ev (productFrame X U i) B

theorem product_ortho (X : Type) [Fintype X] [DecidableEq X] {U : Op Bool} (u : Ortho U) :
    Ortho (productFrame X U) := by
  intro i j
  change pureVec (fun x => U (i x)) ⬝ᵥ pureVec (fun x => U (j x)) = _
  rw [pure_dot]
  split_ifs with h
  · subst j
    exact prod_eq_one fun x _ => by rw [u,ite_eq_left rfl]
  obtain ⟨x,g⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ x) (by rw [u,ite_eq_right g])

theorem product_loc (f : X → Vec Bool) (x : X) (A : Op Bool) :
    piece x A *ᵥ pureVec f = pureVec (Function.update f x (A *ᵥ f x)) := by
  funext s
  rw [piece,(place_law x).app,pure_at _ x s,Function.update_self]
  have h (v : X → Vec Bool) (i : Bool) :
      (∏ y ∈ univ.erase x, v y (Function.update s x i y)) =
      ∏ y ∈ univ.erase x, v y (s y) :=
    prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  have h' : (∏ y ∈ univ.erase x, Function.update f x (A *ᵥ f x) y (s y)) =
      ∏ y ∈ univ.erase x, f y (s y) :=
    prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  rw [h']
  simp only [mulVec,dotProduct,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [pure_at _ x,Function.update_self,h,mul_assoc]

theorem prod_ev {U : Op Bool} (u : Ortho U) (i : GroupState X) (x : X) (B : Op Bool) :
    ev (productFrame X U i) (piece x B) = ev (U (i x)) B := by
  change ev (pureVec (fun x => U (i x))) _ = _
  rw [ev,product_loc,pure_dot,prod_eq_single x]
  · rw [Function.update_self];rfl
  · intro y _ hy
    rw [Function.update_of_ne hy,← mass_dot,u.mass_eq]
  · simp

theorem avg_piece (A : Cell.Spin) {U : Op Bool} (u : Ortho U) (B : Op Bool) :
    groupAv A U (liftSum X B) = size X * ∑ b, coin (Cell.len A) b * ev (U b) B := by
  simp only [groupAv,liftSum,ev_sum,prod_ev u]
  exact toss_total X _ (fun i => ev (U i) B)

theorem avg_one {A : Cell.Spin} {U : Op Bool} (a : Represents A U) :
    groupAv A U (1 : Op (GroupState X)) = 1 := by
  have g (i : GroupState X) : ev (productFrame X U i) 1 = 1 := by
    rw [ev,one_mulVec,← mass_dot,(product_ortho X a.1).mass_eq]
  simp only [groupAv,g,mul_one,toss_sum]

theorem avg_z {A : Cell.Spin} {U : Op Bool} (a : Represents A U) :
    groupAv A U (az X) = size X * A.1 := by
  rw [← z_sum,avg_piece _ a.1,a.2.1]

theorem avg_up {A : Cell.Spin} {U : Op Bool} (a : Represents A U) :
    groupAv A U (up X) = size X * (A.2/2) := by
  rw [up,avg_piece _ a.1,a.2.2]

theorem avg_T {A : Cell.Spin} {U : Op Bool} (B : Op (GroupState X)) :
    groupAv A U Bᵀ = groupAv A U B := by simp only [groupAv,ev_T]

end Macro
end HH
