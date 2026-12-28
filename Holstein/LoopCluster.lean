module

public import Holstein.LoopAnnulus

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

theorem trim_closed (p : 3 ≤ L) (w : Closed q) {b : ℕ}
    (t : ∀ y ∈ marks q, sep y z < 3*b+1 ∨ 3*b+2 < sep y z) :
    Closed (trim q (cube z (3*b))) := by
  constructor
  · intro i;funext y;simp [trim,w.zero]
  · intro i j;funext y;simp [trim,w.rev i j];split <;> simp
  intro i j k
  funext x
  simp only [Pi.sub_apply,slope p z t]
  split
  · exact congrFun (w.cycle i j k) x
  rw [sub_zero]

theorem harvest (p : 3 ≤ L) (w : Closed q) (s : wraps z r q) (v : q ≠ 0) :
    ∃ y a, sep y z ≤ r ∧ Closed a ∧ wraps y (3*bulk q) a ∧
      wraps z r (q-a) ∧ 0 < bulk a ∧ bulk (q-a) + bulk a = bulk q := by
  obtain ⟨i,j,y,e⟩ : ∃ i j x, q i j x ≠ 0 := by
    by_contra! h;exact v (funext fun i => funext fun j => funext (h i j))
  obtain ⟨b,l,u⟩ := gap q y
  refine ⟨y,trim q (cube y (3*b)),le_of_not_gt fun h => e (s i j y h),trim_closed p w u,
    fun i j x h => ?_,fun i j x h => ?_,bulk_pos ?_,remove_mass ..⟩
  · simp [trim,in_cube,show ¬sep x y ≤ 3*b by omega]
  · simp [trim,s i j x h]
  intro t
  have a := congrFun (congrFun (congrFun t i) j) y
  simp [trim,in_cube,sep_self,e] at a

omit [NeZero L] in
theorem wraps.up (s : wraps z r q) (e : r ≤ R) : wraps z R q :=
  fun _ _ _ h => s _ _ _ (e.trans_lt h)

end Loop
end HH
