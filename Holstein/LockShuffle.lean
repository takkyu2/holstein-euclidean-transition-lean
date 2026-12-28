module

public import Holstein.JoinRelabel

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {I J K M : Type}


def swap (I J K M : Type) : (I × J) × (K × M) ≃ (I × K) × (J × M) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem rearrange (a : Op I) (b : Op J) (c : Op K) (d : Op M) :
    rel (swap I J K M) (tensor (tensor a c) (tensor b d)) =
      tensor (tensor a b) (tensor c d) := by
  ext i j
  exact mul_mul_mul_comm _ _ _ _

theorem rearrange_box (a : COp I) (b : COp J) (c : COp K) (d : COp M) :
    rel (swap I J K M) (box (box a c) (box b d)) = box (box a b) (box c d) := by
  ext i j
  exact mul_mul_mul_comm _ _ _ _

theorem rearrange_apart [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq M]
    (a : Op I) (b : Op J) (c : Op K) (d : Op M) :
    rel (swap I J K M) (apart (apart a c) (apart b d)) =
      apart (apart a b) (apart c d) := by
  have f : (1:Op (I × K)) = tensor (1:Op I) (1:Op K) := Macro.ten_one.symm
  have g : (1:Op (J × M)) = tensor (1:Op J) (1:Op M) := Macro.ten_one.symm
  rw [apart,f,g]
  simp only [apart,add_left,add_right,rel_plus,rearrange]
  simp only [Macro.ten_one]
  abel

end Lock
end HH
