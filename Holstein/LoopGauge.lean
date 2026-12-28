module

public import Holstein.LoopLocalPrimitive

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

def held (z : Sites d L) (r : ℕ) (F : Glow.Field d L) :=
  ∀ x i, r < sep x z → F (x,i) = 0

theorem piece_held (w : Closed q) (s : wraps z r q) (b : 2*r+1<L) :
    held z r (lift (piece z r q)) := by
  intro x i e;rw [lift_val,piece_support w s b i e];simp

omit [NeZero L] in
theorem held.expand (h : held z r F) (e : r ≤ R) : held z R F :=
  fun x i t => h x i (e.trans_lt t)

omit [NeZero L] in
theorem held.sub {G : Glow.Field d L} (h : held z r F) (g : held z r G) : held z r (F-G) := by
  intro x i t
  rw [PiLp.sub_apply,h x i t,g x i t,sub_self]

theorem small_gauge {G : Glow.Field d L} (p : 2 ≤ d) (b : 2*r+1<L)
    (s : held z r F) (t : held z r G) (u : encodes F q) (v : encodes G q) :
    ∃ f, F-G = Glow.grad f ∧ ∀ x, r < sep x z → f x = 0 := by
  have w : C (unpack (F-G)) = 0 := by
    have e : unpack (F-G) = unpack F - unpack G := by funext i x;rfl
    rw [e,C_sub]
    funext i j x
    simp only [Pi.sub_apply,spin,u x i j,v x i j,sub_self];rfl
  obtain ⟨f,h,r⟩ := local_exact (z:=z) p b w (fun i x e => (s.sub t) x i e)
  exact ⟨f,by ext ⟨x,i⟩;exact (congrFun (congrFun h i) x).symm,r⟩

end Loop
end HH
