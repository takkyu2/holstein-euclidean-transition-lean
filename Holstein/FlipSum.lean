module

public import Holstein.RailCredit

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {α β γ : Type} {g : β → α → α} {P : α → Prop}
    {p : List β} {f h : α → ℝ≥0∞} {a : α}

def orbit (g : β → α → α) : List β → (α → ℝ≥0∞) → α → ℝ≥0∞
  | [], f, a => f a
  | i::p, f, a => orbit g p f a + orbit g p f (g i a)

theorem orbit_add (g : β → α → α) (p : List β) (f h : α → ℝ≥0∞) (a : α) :
    orbit g p (fun z => f z + h z) a = orbit g p f a + orbit g p h a := by
  induction p generalizing a with
  | nil => rfl
  | cons i p ih => rw [orbit,orbit,orbit,ih,ih,add_add_add_comm]

theorem orbit_mul (g : β → α → α) (p : List β) (f : α → ℝ≥0∞) (c : ℝ≥0∞) (a : α) :
    orbit g p (fun z => c*f z) a = c*orbit g p f a := by
  induction p generalizing a with
  | nil => rfl
  | cons i p ih => rw [orbit,orbit,ih,ih,mul_add]

theorem orbit_sum (g : β → α → α) (p : List β) (s : Finset γ)
    (f : γ → α → ℝ≥0∞) (a : α) :
    orbit g p (fun z => ∑ i ∈ s, f i z) a = ∑ i ∈ s, orbit g p (f i) a := by
  induction p generalizing a with
  | nil => simp [orbit]
  | cons i p ih => simp only [orbit,ih,sum_add_distrib]

theorem orbit_guard (g : β → α → α) (p : List β) (P : α → Prop) [DecidablePred P]
    (h : ∀ i ∈ p, ∀ z, P z → P (g i z)) (f : α → ℝ≥0∞) (x : α) (t : P x) :
    orbit g p (fun y => if P y then f y else 0) x = orbit g p f x := by
  induction p generalizing x with
  | nil => simp [orbit,t]
  | cons i p ih =>
    have e : ∀ i ∈ p, ∀ z, P z → P (g i z) := fun i k => h i (List.mem_cons_of_mem _ k)
    rw [orbit,orbit,ih e x t,ih e _ (h i List.mem_cons_self x t)]

end Flip
end HH
