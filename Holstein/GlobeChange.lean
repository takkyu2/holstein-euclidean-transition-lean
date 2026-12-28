module

public import Holstein.GlobeLocal
public import Holstein.WavePiece

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} {a x y z : Sites d L} {i j k : Fin d}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
variable {A B C D : Finset (Roads d L)} {H : Glow.Field d L} {W : Glow.Field d L → ℝ}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}

theorem off_inner (a : F ∈ spanOn A) (b : G ∈ spanOn Aᶜ) : inner ℝ F G = 0 := by
  rw [field_inner]
  refine sum_eq_zero fun i _ => sum_eq_zero fun x _ => ?_
  by_cases h : (x,i) ∈ A
  · rw [off_iff.mp b _ h,mul_zero]
  rw [on_iff.mp a _ h,zero_mul]

theorem outside (t : I ≤ spanOn A) (b : G ∈ spanOn Aᶜ) : I.starProjection G = 0 := by
  have v : G ∈ Iᗮ := (I.mem_orthogonal G).mpr fun _ e => off_inner (t e) b
  exact sub_eq_self.mp (cut_eq v)

theorem Separates.replace (s : Separates A U) (t : space o' ≤ spanOn A)
    (p : allowed o' U) (k : ℝ) : Near A U (restore o' k U) := by
  intro x v h
  have e : reduce o' U (x+v) = (U (x+v)-U x)+reduce o' U x := by
    refine reduce_delta p p fun w j => ?_
    have a := s x v h w (t j)
    unfold rect at a
    linarith only [a]
  simp only [restore,fill,e,map_add,outside t h,add_zero]
  ring

theorem Near.zero_lip : Near A U V ↔ Lip (spanOn Aᶜ) U V 0 := by
  simp only [Near,Lip,zero_mul,abs_nonpos_iff,sub_eq_zero]

theorem near_unite (e : ∀ i, Near A U (T i)) : Near A U (unite T) :=
  Near.zero_lip.mpr (soft fun i => Near.zero_lip.mp (e i))

theorem Near.off (e : Near A U V) (p : Lip (spanOn B) W U s) (d : Disjoint A B) :
    Lip (spanOn B) W V s := by
  intro x v h
  rw [show V (x+v)-W (x+v)-(V x-W x) = U (x+v)-W (x+v)-(U x-W x) by
    linarith only [e x v (to_off d.symm h)]]
  exact p _ _ h

end Globe
end HH
