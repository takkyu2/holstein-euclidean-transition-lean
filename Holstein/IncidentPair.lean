module

public import Holstein.EndFactor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

/-- One visit to the isolated cell. Time runs from right to left in
matrix multiplication. The labels on the external edge are retained. -/
structure Visit (X : Type) where
  x : Site X
  y : Site X
  s : Bool
  r : Bool
  u : Bool
  v : Bool
  dt : ℝ
  loss : ℝ
  lag : ℝ

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

namespace Visit

def valid (z : Visit X) : Prop := 0 < z.dt ∧ 0 ≤ z.loss ∧ 0 < z.lag

def leave (z : Visit X) : Plan X :=
  (.extended z.dt z.loss,false,(incoming z.x z.s z.u)ᵀ)

def arrive (z : Visit X) : Plan X :=
  (.brief z.lag,true,incoming z.y z.r z.v)

def plans (z : Visit X) := [z.leave,z.arrive]

def op (z : Visit X) (K : ℕ) :=
  parity X K false * (enter K z.x z.s z.u)ᵀ *
    (kernel (base X K) z.lag * (parity X K true * enter K z.y z.r z.v))

theorem select_eq (K : ℕ) (b : Bool) :
    select (oddSector (X:=X) (K:=K)) b = complexify (parity X K b) := by
  ext i j
  simp only [select,complexify,map_apply,parity,diagonal_apply]
  split_ifs <;> simp

theorem leave_op (z : Visit X) (K : ℕ) :
    (slice K (realize 1 z.leave)).2.2 = complexify (enter K z.x z.s z.u)ᵀ := by
  change ((incoming z.x z.s z.u).submatrix number number)ᵀ = _
  rw [enter_matrix]
  rfl

theorem arrive_op (z : Visit X) (K : ℕ) :
    (slice K (realize 1 z.arrive)).2.2 = complexify (enter K z.y z.r z.v) :=
  enter_matrix ..

theorem sound (z : Visit X) (h : z.valid) (p : Plan X) (hp : p ∈ z.plans) : Sound p := by
  simp only [plans,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · refine ⟨⟨h.1,h.2.1⟩,fun K => ?_⟩
    rw [leave_op]
    exact qualify (bound_enter ..).T
  · refine ⟨h.2.2,fun K => ?_⟩
    rw [arrive_op]
    exact qualify (bound_enter ..)

theorem insertion_eq (z : Visit X) (K : ℕ) :
    insertion K (realize 1 z.leave) *
      (complexify (kernel (base X K) z.lag) * insertion K (realize 1 z.arrive)) =
      complexify (z.op K) := by
  simp only [op,cMul,insertion,localOp,leave_op,arrive_op,select_eq]
  rfl

theorem visit_cut (z : Visit X) (w : Edge X → ℝ) (h : ℝ) (K : ℕ) :
    (z.plans.map (term w h K)).prod =
    complexify (pad (atomGround K) (kernel (Flow.spin w h) z.dt)) * complexify (z.op K) := by
  simp only [plans,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,term,
    Matrix.mul_assoc]
  rw [← z.insertion_eq]
  rfl

end Visit

end EndTrace
end HH
