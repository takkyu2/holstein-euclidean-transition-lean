module

public import Holstein.Corrector

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

theorem quadratic {I : Type} [Fintype I] (u v : Vec I) (t : ℝ) {A : Op I}
    (a : Aᵀ = A) :
    ev (u+t • v) A = ev u A + 2*t*((A *ᵥ u) ⬝ᵥ v) + t^2 * ev v A := by
  have e : u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,a]
  simp only [ev,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,e]
  rw [dotProduct_comm v (A *ᵥ u)]
  ring

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem normal_mass (K : ℕ) (w : Edge X → ℝ) (t : ℝ) {v : Vec (Spins X)}
    (hv : mass v = 1) : mass (corrected K w t v) = 1+t^2 * mass (raised K w v) := by
  simp only [corrected,mass_dot,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,orthogonal,
    dotProduct_comm (raised K w v) (low K v)]
  rw [← mass_dot,low_norm,hv]
  ring

theorem raised_charge (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    (diagonal total *ᵥ low K v) ⬝ᵥ raised K w v = 0 := by
  have q : diagonal total * rotate K w = rotate K w * diagonal total :=
    sub_eq_zero.mp (global_charge (K:=K) w)
  have r := congrArg Matrix.transpose q
  simp only [transpose_mul,diagonal_transpose] at r
  rw [raised,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,r,← mulVec_mulVec,
    unraise,mulVec_zero,zero_dotProduct]

theorem kinetic_cross (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    (kinetic K w *ᵥ low K v) ⬝ᵥ raised K w v = ev (low K v) (bonus K w) := by
  rw [← second_order,ev_mul,kinetic_T]
  rfl

theorem raised_energy (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) :
    ev (raised K w v) (diagonal energy) = ev (low K v) (bonus K w) := by
  rw [ev,action,dotProduct_comm,kinetic_cross]

theorem energy_identity (K : ℕ) (w : Edge X → ℝ) (v : Vec (Spins X)) (t h : ℝ) :
    ev (corrected K w t v) (ham K w t (t^2*h)) =
      -t^2 * score w h (low K v) -
      t^3 * ev (raised K w v) (kinetic K w) -
      t^4 * h * ev (raised K w v) (diagonal total) := by
  have q : ev (low K v) (diagonal energy) = 0 := by rw [ev,low_energy,dotProduct_zero]
  rw [ham,ev_sub,ev_sub,ev_smul,ev_smul,corrected,quadratic _ _ _ (diagonal_transpose _),
    quadratic _ _ _ (kinetic_T K w),quadratic _ _ _ (diagonal_transpose (total (I:=X) (K:=K))),
    q,low_energy,zero_dotProduct,raised_energy,kinetic_vacuum,kinetic_cross,raised_charge,score]
  ring

end Flow
end HH
