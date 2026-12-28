module

public import Holstein.LabelLimits

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}
variable {σ : Kinds k}

def aligned (d : Bool) (v : Visit Unit) := d = false ∧ v.x.1 = v.y.1 ∧ v.v = v.u

open scoped Classical

def localValue (p : Point) (d : Bool) (v : Visit Unit) :=
  if aligned d v then exp (v.lag/8) * exactAmp v.s v.r v.lag * symbol (letterOf v) p else 0

theorem factorized (x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color)
    (σ : Kinds k) (z : Tape k) :
    classic x y s ρ a σ z = ((ρ a * ∏ j, localValue (Phase.tip x y s a) (σ j) (z j) : ℝ):ℂ) := by
  by_cases d : ∀ j, aligned (σ j) (z j)
  · have u : sameOnly σ := fun j => (d j).1
    have v : Matches z := fun j => (d j).2
    simp only [classic,ite_eq_left u,weighted,idealAt,ite_eq_left v,localValue,ite_eq_left (d _),
      weight,totalOdd,wordWeight,Fin.sum_ofFn,Fin.prod_ofFn,Finset.sum_div,
      Real.exp_sum,mono,bareList,spell,List.map_ofFn,Function.comp_def,prod_mul_distrib]
  obtain ⟨j,e⟩ := not_forall.mp d
  rw [prod_eq_zero (mem_univ j) (show localValue (Phase.tip x y s a) (σ j) (z j) = 0 by
    rw [localValue,ite_eq_right e]),mul_zero,Complex.ofReal_zero]
  rw [classic]
  split
  · next h =>
      have q : ¬Matches z := fun i => e ⟨h j,i j⟩
      rw [weighted,idealAt,ite_eq_right q,mul_zero,Complex.ofReal_zero]
  rfl

def Error (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color)
    (σ : Kinds k) (z : Tape k) :=
  mse (fullHH m t c h s.2 a σ z) (classic x y s ρ a σ z)
def Middle (m : ℕ) (c h x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color)
    (σ : Kinds k) (z : Tape k) :=
  mse (middleSpin m c h s.2 a σ z) (classic x y s ρ a σ z)

theorem ordered_l2 (e : Meeting c H x y s) (p : Law c f x y s ρ) (a : Color)
    (σ : Kinds k) (u : Fits z) (o : 0 ≤ adjust z) :
    Tendsto (fun m => limUnder (𝓝[>] 0) (fun t => Error m t c (f m) x y s ρ a σ z))
      atTop (𝓝 0) := by
  refine (second_l2 e p a σ u).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m h
  let : NeZero m := ⟨by omega⟩
  exact (first_l2 m e.cpos (f m) s.2 a σ u o (classic x y s ρ a σ z)).limUnder_eq.symm

theorem cell_l2 (d : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s h, Meeting c H x y s ∧ Center c H (Ratio d c x y s) h ∧
      ∀ ℓ : ℕ → ℝ, ∀ l, Tendsto ℓ atTop (𝓝 l) → ∀ k, ∀ a : Color, ∀ σ : Kinds k, ∀ z : Tape k,
      Fits z → 0 ≤ adjust z →
      Tendsto (fun m => limUnder (𝓝[>] 0) (fun t =>
        Error m t c (atTilt c x y s h ℓ m) x y s (massAt (Ratio d c x y s) l) a σ z))
        atTop (𝓝 0) := by
  obtain ⟨H,x,y,s,h,e,j,_⟩ := center_law d c hc
  exact ⟨H,x,y,s,h,e,j,fun _ _ t _ a σ _ u o =>
    ordered_l2 e (law_tilt e j (exp_pos _) t) a σ u o⟩

end T5
end HH
