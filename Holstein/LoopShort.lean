module

public import Holstein.LoopCluster

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

theorem encodes.add {G : Glow.Field d L} {a : Tile d L ℤ}
    (w : encodes F q) (v : encodes G a) : encodes (F+G) (q+a) := by
  intro x i j
  rw [show Glow.curl (F+G) x i j = Glow.curl F x i j + Glow.curl G x i j by
    simp only [Glow.curl,PiLp.add_apply];ring,w x i j,v x i j]
  simp [Arc.step,add_mul]

theorem short_field {q : Tile d L ℤ} (p : 3 ≤ d) (h : 3 ≤ L) {M : ℕ} (b : 2*(3*M)+1 < L)
    (w : Closed q) (s : wraps z r q) (t : bulk q ≤ M) :
    ∃ F, encodes F q ∧ held z (3*M+r) F ∧ ‖F‖ ≤ (bulk q:ℝ)*fee d (3*M) M := by
  by_cases u : q = 0
  · subst q;refine ⟨0,fun x i j => ?_,fun _ _ _ => rfl,?_⟩
    · simp [Glow.curl,Arc.step]
    rw [norm_zero];unfold fee;positivity
  obtain ⟨y,a,j,e,k,l,g,m⟩ := harvest h w s u
  have c := k.up (by omega : 3*bulk q ≤ 3*M)
  obtain ⟨F,o,i,f⟩ := short_field p h b (w.sub e) l (by omega : bulk (q-a) ≤ M)
  let G := lift (piece y (3*M) a)
  have v := encodes_lift (piece y (3*M) a)
  rw [piece_exact (by omega) e c b (fun h => by omega)] at v
  refine ⟨F+G,by have y' := o.add v;rw [sub_add_cancel] at y';exact y',?_,?_⟩
  · intro x i' n
    have t : 3*M < sep x y := by have := triangle x y z;omega
    rw [PiLp.add_apply,i _ _ n,show G (x,i') = 0 from piece_held e c b _ _ t,zero_add]
  have g₁ : ‖G‖ ≤ fee d (3*M) M :=
    (piece_norm e c b).trans (by unfold fee;gcongr;omega)
  refine (norm_add_le F G).trans ((add_le_add f g₁).trans ?_)
  have n : (bulk (q-a):ℝ) + 1 ≤ bulk q := by exact_mod_cast (show bulk (q-a)+1 ≤ bulk q by omega)
  have j₁ := mul_le_mul_of_nonneg_right n (show 0 ≤ fee d (3*M) M by unfold fee;positivity)
  linarith only [j₁]
termination_by bulk q
decreasing_by omega

end Loop
end HH
