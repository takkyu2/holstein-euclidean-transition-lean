module

public import Holstein.TrunkRadius

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}

def represents (q : Loop.Tile d L ℤ) (a : Token d L) :=
  ∃ (u : Loop.Chain d L ℤ) (f : Sites d L → ℝ), Loop.C u = Loop.trim q a.core ∧
    a.move = Loop.lift u - Glow.grad f ∧
    ∀ x, outer a.n ≤ sep x a.z → f x = 0

structure Matches (b : ℕ) (k : ℝ) (q : Loop.Tile d L ℤ)
    (G : Glow.Field d L) (a : Token d L) : Prop where
  good : a.Good k
  grade : a.n = rank b (load q) a.core
  wet : a.wet = Glow.limitTo (foot a.core) G
  lift : represents q a

theorem encoded (e : Loop.C u = q) (f : Sites d L → ℝ) :
    Loop.encodes (Loop.lift u - Glow.grad f) q := by
  intro x i j
  rw [← e,← Loop.lift_curl]
  have t := Glow.exact_zero f x i j
  simp only [Glow.curl,PiLp.sub_apply] at t ⊢
  linarith only [t]

theorem realize (h : 3 ≤ L) (d₀ : 2 ≤ d) (d₁ : d ≤ 3) (c : k ≤ unit b)
    (g : ∀ i, |G i| ≤ π) (i : z ∈ A)
    (v : Loop.Closed (Loop.trim q A)) (e : neutral q A)
    (a : n = rank b (load q) A) (r : 2*outer n+1 < L) :
    ∃ w : Token d L, w.core=A ∧ w.z=z ∧ Matches b k q G w := by
  have t : Fits b (load q) A n := by rw [a];apply rank_ok
  have j : diam A ≤ dimBox n := by rw [a];apply diam_rank
  have o := dim_outer n
  have y := inner_pos n
  have b' := inside_size t
  have s := outer_ge n
  have w := trim_wrap i j q
  have l : d = 2 → ∀ i j, Loop.net (Loop.trim q A i j) = 0 := by
    intro p m u;rw [trim_net];apply e p
  let P := Loop.piece z (dimBox n) (Loop.trim q A)
  have f : Loop.C P = Loop.trim q A := Loop.piece_exact d₀ v w (by omega) l
  obtain ⟨u,p,th⟩ := Loop.smooth d₀ h (n:=780*n) (by change
      2*(3*Loop.bulk (Loop.trim q A)+4*dimBox n+1)+1<L;omega) v w l
  let V := Loop.lift P - Glow.grad u
  have u' : ∀ x, 3*Loop.bulk (Loop.trim q A)+4*dimBox n+1 < sep x z → u x = 0 := p
  refine ⟨⟨n,z,A,V,Glow.limitTo (foot A) G⟩,rfl,rfl,⟨?_,a,rfl,⟨P,u,f,rfl,?_⟩⟩⟩
  · refine ⟨show 0 < n by rw [a];apply rank_pos,r,i,fun x t => (dist_le t i).trans
      (j.trans (dim_inner n)),?_,?_,Globe.mask_on _ _,motion_bound d₁ g c t th⟩
    · have b := (Loop.piece_held v w (by omega)).expand (dim_inner n)
      exact held_span (b.sub ((grad_held h u').expand b'))
    intro x g i j
    change Glow.curl V x i j = 0
    unfold V
    rw [encoded f u]
    simp [Loop.trim,g,Arc.step]
  intro x hx
  apply u'
  change outer n ≤ sep x z at hx
  omega

end Trunk
end HH
