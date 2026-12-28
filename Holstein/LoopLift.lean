module

public import Holstein.LoopFee

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

def unpack (F : Glow.Field d L) : Chain d L ℝ := fun i x => F (x,i)
def pack (u : Chain d L ℝ) : Glow.Field d L := Glow.vec fun e => u e.2 e.1
def lift (u : Chain d L ℤ) := pack fun i x => Arc.step (u i x)

omit [NeZero L] in
theorem lift_val (u : Chain d L ℤ) (x i) : lift u (x,i) = (u i x:ℝ)*(2*π) := rfl

omit [NeZero L] in
theorem lift_add (u v : Chain d L ℤ) : lift (u+v) = lift u+lift v := by
  ext ⟨x,i⟩
  simp [lift_val,add_mul]

omit [NeZero L] in
theorem lift_sub (u v : Chain d L ℤ) : lift (u-v) = lift u-lift v := by
  ext ⟨x,i⟩
  simp [lift_val,sub_mul]

theorem lift_grad (f : Sites d L → ℤ) : lift (Gd f) = Glow.grad (Arc.step ∘ f) := by
  ext ⟨x,i⟩
  rw [lift_val,Glow.grad_eval,Gd,D]
  simp [Arc.step,sub_mul]

theorem spin (F : Glow.Field d L) (i j x) : C (unpack F) i j x = Glow.curl F x i j := by
  simp only [C,D,unpack,Pi.sub_apply,Glow.curl];ring

theorem lift_curl (u : Chain d L ℤ) (i j x) :
    Glow.curl (lift u) x i j = Arc.step (C u i j x) := by
  simp only [Glow.curl,lift_val,C,D,Pi.sub_apply,Arc.step,Int.cast_sub];ring

theorem in_flat (b : 2*r+1 < L) (j : ∀ i j x, sep x z ≤ r → Glow.curl F x i j = 0) :
    F ∈ Glow.flat (Glow.box z r) := by
  obtain ⟨f,t⟩ := patch (unpack F) (by intro i k x w;rw [spin,j i k x w]) b
  exact ⟨f,fun ⟨x,i⟩ h => (t i x (mem_filter.mp h).2).symm⟩

end Loop
end HH
