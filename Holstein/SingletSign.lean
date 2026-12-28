module

public import Holstein.LagIntegral

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Bridge

open MeasureTheory Matrix Heat Flow Word Macro Transport EndTrace Moment Phase T5

def chip (r γ : Bool) : Bool := if r then !γ else γ
def spinSign (r γ : Bool) := sign r * sign γ
def ionPair {K : ℕ} (p q : Bool) (n m : Ph K) : Duo K := (((true,p),n),((true,q),m))
def inbound (K : ℕ) (r γ : Bool) : Op (Duo K) :=
  if r then (directed K γ)ᵀ else directed K γ

/-- The CAR sign for a single electron entering a two-ion intermediate state.
Here r=true sends the electron from the first ion to the second. -/
theorem inbound_entry {K : ℕ} (a b r γ p q : Bool) (n m : Ph K) :
    inbound K r γ (ionPair p q n m) (vac a,vac b) =
      if a = r ∧ b = !r ∧ p = chip r γ ∧ q = chip (!r) γ then
        spinSign r γ * shift r 0 n * shift (!r) 0 m else 0 := by
  have e : sign true = -1 := rfl
  have f : sign false = 1 := rfl
  cases r <;> simp only [inbound,Bool.false_eq_true,ite_false,ite_true,directed,
    electron_single,ionPair,vac,ionize,unitM,tensor,disp,chip,spinSign,
    Matrix.of_apply,Matrix.mul_diagonal,Matrix.transpose_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,e,f] <;> simp
  all_goals split_ifs <;> first | ring1 | grind

theorem chip_complement (r γ : Bool) : chip (!r) γ = !(chip r γ) := by
  cases r <;> simp [chip]

theorem signs (r γ : Bool) : spinSign r γ = sign (chip r γ) := by
  cases r <;> cases γ <;> norm_num [spinSign,chip,sign]

theorem sign_cancel {r γ s η : Bool} (h : chip r γ = chip s η) :
    spinSign s η * spinSign r γ = 1 := by
  rw [signs,signs,h]
  cases chip s η <;> norm_num [sign]

theorem chip_swap (s a b : Bool) : chip s a = b ↔ a = chip s b := by
  cases s <;> cases a <;> cases b <;> simp [chip]

def half (A : ℝ) (r : Bool) := Complex.exp (-Complex.I * (sign r:ℂ) * A / 2)
def pairPhase (A : ℝ) (s r : Bool) := Complex.exp (Complex.I * (sign s - sign r) * A / 2)

theorem phase_combine (A : ℝ) (s r : Bool) :
    half A (!s) * half A r = pairPhase A s r := by
  rw [half,half,pairPhase,← Complex.exp_add]
  congr 1
  have a : sign (!s) = -sign s := by cases s <;> simp [sign]
  rw [a,Complex.ofReal_neg]
  ring

theorem half_norm (A : ℝ) (r : Bool) : ‖half A r‖ = 1 := by
  rw [half,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

end Bridge
end HH
