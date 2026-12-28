module

public import Holstein.BandChoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment


open Color
variable {c H x y r l : ℝ} {s : Cell.Spin} {h ℓ f : ℕ → ℝ} {ρ : Color → ℝ}
    {w : Text} {q : Visits}

def mix (x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (g : Point → ℝ) :=
  ρ cp * g (poleP x y) + ρ cm * g (poleM x y) + ρ sc * g (plane s)
def pureMass (a : Bool) : Color → ℝ
  | cp | cm => if a then 0 else 1/2
  | sc => if a then 1 else 0

def Law (c : ℝ) (f : ℕ → ℝ) (x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) :=
  ∀ g : Cell.Spin → ℝ, Continuous g → Masked g → ∀ w : Text, ∀ q : Visits, Legal q →
    Tendsto (fun n => timeValue (Fin n) c (f n) g w q)
      atTop (𝓝 (mix x y s ρ (test g (w ++ bareList q))))

theorem law_tilt (e : Meeting c H x y s) (a : Center c H r h) (p : 0 < r)
    (t : Tendsto ℓ atTop (𝓝 l)) : Law c (atTilt c x y s h ℓ) x y s (massAt r l) := by
  intro g u d w q z
  rw [show mix x y s (massAt r l) = tiltedValue x y s r l by
    funext g;unfold mix massAt tiltedValue;ring]
  exact time_tilt e a p t u d w z

theorem law_far (e : Meeting c H x y s) (a : Center c H r h) (p : 0 < r) (b : Bool)
    (t : Tendsto ℓ atTop atTop) (i : Tendsto (far h ℓ c x y s b) atTop (𝓝 H)) :
    Law c (far h ℓ c x y s b) x y s (pureMass b) := by
  intro g u d w q z
  rw [show mix x y s (pureMass b) = pureValue x y s b by
    funext g
    cases b <;> simp [mix,pureMass,pureValue,symmTest,poleP,poleM];ring]
  exact time_far e a p b t i u d w z

theorem mask_mix (v : 3/4 ≤ wc x y) (s : Cell.Spin) (a : Color) (ρ : Color → ℝ) (w : Text) :
    mix x y s ρ (test (mask a) w) = ρ a * classical w (tip x y s a) := by
  change ρ cp * (chargeRead (mask a) (tip x y s cp) * _) +
    ρ cm * (chargeRead (mask a) (tip x y s cm) * _) +
    ρ sc * (chargeRead (mask a) (tip x y s sc) * _) = _
  rw [color_test s v,color_test s v,color_test s v]
  cases a <;> simp [tip]

theorem neutral_read (u : Law c f x y s ρ) (v : 3/4 ≤ wc x y) (z : Legal q)
    (a : Color) (d : demand q = 0) :
    Tendsto (fun n => chrono c (f n) (term (Fin n) s.2 a (demand q)) q)
      atTop (𝓝 (ρ a * mono (bareList q) (tip x y s a))) := by
  have j := u (mask a) (mask_cont a) (mask_ok a) [] q z
  have o : Moment.total (bareList q) = 0 := neg_eq_zero.mp d
  rw [List.nil_append,mask_mix v,classical,ite_eq_left o] at j
  simpa only [timeValue,eval,List.map_nil,List.prod_nil,mul_one,term,ite_eq_left d] using j

theorem read_one (X : Type) [Fintype X] [DecidableEq X] :
    readOp X (fun _ => 1) = 1 := diagonal_one

theorem plain (u : Law c f x y s ρ) (z : Legal q) (w : Text)
    (d : Moment.total (w ++ bareList q) = 0) :
    Tendsto (fun n => chrono c (f n) (eval (Fin n) w) q)
      atTop (𝓝 (mix x y s ρ (mono (w ++ bareList q)))) := by
  have j := u (fun _ => 1) continuous_const (by intro p _; exact (abs_one (α:=ℝ)).le) w q z
  simpa only [timeValue,read_one,one_mul,mix,test,chargeRead,classical,ite_eq_left d] using j

end Phase
end HH
