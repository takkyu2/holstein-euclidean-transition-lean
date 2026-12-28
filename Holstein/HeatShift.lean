module

public import Holstein.InfiniteT2

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Op I} {r s δ : ℝ}

def sumZ (A : Op I) (r : ℝ) := Z A (frame A) r
def squareRoot (A : Op I) (r : ℝ) := root A (frame A) r

theorem squared (a : Aᵀ = A) (r : ℝ) :
    squareRoot A r * squareRoot A r = kernel A r := by
  have e : squareRoot A r = kernel A (r/2) := by
    rw [kernel,show 2*(r/2) = r by ring];rfl
  rw [e,kernel_mul a,add_halves]

theorem mass_root (a : Aᵀ = A) (r : ℝ) : ∑ i, mass (squareRoot A r i) = sumZ A r :=
  root_mass (complete a).1 _ _

def Dom (A B : Op I) (r s δ : ℝ) := ∀ v, mass v = 1 → s*ev v B ≤ r*ev v A + δ

theorem comparison [Nonempty I] (a : Aᵀ = A) (b : Bᵀ = B) (h : Dom A B r s δ) :
    sumZ A r ≤ exp δ * sumZ B s := by
  have e := (variational a (complete a) r s B b).trans (average_bound _ _ _ _ δ
    (fun i => by linarith only [h _ ((complete a).1.mass_eq i)]))
  rw [sub_le_iff_le_add,logZ,logZ] at e
  have p := Real.exp_le_exp.mpr e
  rw [Real.exp_add,Real.exp_log (Z_pos ..),Real.exp_log (Z_pos ..)] at p
  exact p

theorem compare_roots (a : Aᵀ = A) (b : Bᵀ = B) (h : Dom A B r s δ) :
    exp (-δ/2) * sumZ A r ≤ hs (squareRoot A r) (squareRoot B s) := by
  unfold squareRoot sumZ Z
  rw [root,hs_mix,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e := (complete a).1.mass_eq i
  rw [← weight_sq A (frame A) r i,sq,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (root_lower (complete b) b e s))
    (weight_pos ..).le
  rw [weight,← Real.exp_add,exp_le_exp]
  linarith only [h _ e]

theorem hs_shift (a : Aᵀ = A) (b : Bᵀ = B) (h : Dom A B r s δ) :
    ∑ i, mass (squareRoot A r i - squareRoot B s i) ≤
      sumZ A r + sumZ B s - 2 * (exp (-δ/2) * sumZ A r) := by
  rw [hs_sub,mass_root a,mass_root b]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (compare_roots a b h) (by norm_num)) _

theorem Close.trans {T : Type} {l : Filter T} {Y : T → Type} [∀ p, Fintype (Y p)]
    {M N P : ∀ p, COp (Y p)} (m : Close l M N) (n : Close l N P) :
    Close l M P := by
  obtain ⟨a,b,hb,h⟩ := m
  obtain ⟨c,d,hd,g⟩ := n
  refine ⟨max a c,fun x => b x+d x,by simpa using hb.add hd,?_⟩
  filter_upwards [h,g] with x u v
  refine ⟨u.1.mono (le_max_left ..),v.2.1.mono (le_max_right ..),?_⟩
  convert u.2.2.add v.2.2 using 1
  abel

end Word
end HH
