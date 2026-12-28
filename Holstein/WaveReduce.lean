module

public import Holstein.WaveStack

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}
variable {W : E → ℝ} {l : List E}

theorem transmit_at (p : allowed l U) (q : allowed l V) (r : allowed l W)
    (e : ∀ x, ∀ u ∈ space l, a ≤ U (x+(v+u)) + V (x-(v+u)) - 2*W x) (x : E) :
    a ≤ reduce l U (x+v) + reduce l V (x-v) - 2*reduce l W x := by
  induction l generalizing v x with
  | nil =>
    have y := e x _ (space []).zero_mem
    rwa [add_zero] at y
  | cons d l ih =>
    rw [allowed] at p q r
    simp only [reduce]
    refine below (p.1 _) (q.1 _) (r.1 _) fun s t => ?_
    let z := x + ((s+t)/2) • d
    let m := ((s-t)/2) • d
    have j : z+(v+m) = x+v+s • d := by
      unfold z m
      rw [add_add_add_comm,← add_smul,show (s+t)/2+(s-t)/2 = s by ring]
    have k : z-(v+m) = x-v+t • d := by
      unfold z m
      rw [add_sub_add_comm,← sub_smul,show (s+t)/2-(s-t)/2 = t by ring]
    simp only [line]
    rw [← j,← k]
    refine ih p.2 q.2 r.2 (v:=v+m) ?_ z
    intro y u h
    rw [add_assoc v]
    exact e y _ (space_iff.mpr ⟨_,u,h,rfl⟩)

theorem transmit (p : allowed l U) (q : allowed l V) (r : allowed l W)
    (e : ∀ x, ∀ u ∈ space l, a ≤ U (x+u) + V (x-u) - 2*W x) (x : E) :
    a ≤ reduce l U x + reduce l V x - 2*reduce l W x := by
  simpa using transmit_at (v:=0) (a:=a) p q r (by simpa using e) x

theorem transmit_upper (p : allowed l U) (q : allowed l V) (r : allowed l W)
    (e : ∀ x, U x + V x - 2*W x ≤ a) (x : E) :
    reduce l U x + reduce l V x - 2*reduce l W x ≤ a := by
  induction l generalizing x with
  | nil => exact e x
  | cons d l ih =>
    rw [allowed] at p q r
    exact above (p.1 _) (q.1 _) (r.1 _) fun _ => ih p.2 q.2 r.2 _

theorem descend (p : allowed l U) (e : ∀ u ∈ space l, lower U (v+u) a) :
    lower (reduce l U) v a :=
  transmit_at p p p fun x u h => e u h x

theorem ascend (p : allowed l U) (e : upper U v b) :
    upper (reduce l U) v b := by
  induction l with
  | nil => exact e
  | cons d l ih =>
    rw [allowed] at p
    exact up p.1 (ih p.2)

end Wave
end HH
