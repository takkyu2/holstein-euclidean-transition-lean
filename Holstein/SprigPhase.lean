module

public import Holstein.SprigMove

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sprig

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join Period Bend
variable {ρ₀ : Option Bool}
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)

def link (o : Layout W) (x y : W) (t : ℂ) (r γ : Bool) :=
  Bend.pulse t r • complexify (arrow K o x y r γ)

def route (K : ℕ) (o : Layout W) (x y : W) (t : ℂ) :=
  ∑ r : Bool, ∑ γ : Bool, link (K:=K) o x y t r γ

theorem link_pass (o : Layout W) (p : W → ℝ) (x y : W) (r γ : Bool) (i j : State W K)
    {t u : ℂ} (h : u = t + ↑(p x - p y)) :
    link o x y u r γ i j * dial p j = dial p i * link o x y t r γ i j := by
  simp only [link,Matrix.smul_apply,smul_eq_mul,complexify,map_apply]
  by_cases e : arrow K o x y r γ i j = 0
  · simp [e]
  have a := transfer o p x y r γ e
  have w : height p i = sign r * (p x - p y) + height p j := by linarith only [a]
  rw [mul_right_comm,← mul_assoc,Bend.pulse,Bend.pulse,dial,dial,← Complex.exp_add,
    ← Complex.exp_add,h,w]
  push_cast
  ring_nf

theorem pass (o : Layout W) (p : W → ℝ) (x y : W) (i j : State W K)
    {t u : ℂ} (h : u = t + ↑(p x - p y)) :
    route K o x y u i j * dial p j = dial p i * route K o x y t i j := by
  simp only [route,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum,link_pass o p x y _ _ i j h]

theorem off (o : Layout W) (x y : W) :
    route K o x y 0 = complexify (hopMode K o x y) := by
  ext i j
  simp only [route,link,Fintype.sum_bool,Bend.pulse,mul_zero,zero_div,Complex.exp_zero,
    one_smul,arrow,Bool.false_eq_true,ite_true,ite_false,hopMode,complexify,
    Matrix.add_apply,map_apply,Complex.ofReal_add]
  ring

theorem shifted (o : Layout W) (x y : W) (t : ℂ) :
    complexify (hopMode K o x y) + changeHop K o x y t = route K o x y t := by
  rw [← off]
  simp only [route,changeHop,← sum_add_distrib,link,Bend.pulse,mul_zero,zero_div,Complex.exp_zero,
    one_smul,sub_smul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by abel

end Sprig
end HH
