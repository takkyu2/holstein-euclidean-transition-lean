module

public import Holstein.ColorGate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {X : Type} [Fintype X] [DecidableEq X]

variable {m k : ℕ} {z : List (Visit X)} {h c b R : ℝ} {M : Op (Spins X)}

omit [DecidableEq X] in
theorem pair_read (p : Equiv.Perm X) (σ : Spins X) :
    pairZ (config (fun _ => p) σ) = pairZ σ := by
  have d (a : Bool) :
      ∑ i, -sign (config (fun _ => p) σ (a,i)) = ∑ i, -sign (σ (a,i)) :=
    (Fintype.sum_equiv p _ _ (fun i => congrArg (fun b => -sign b)
      (EndTrace.read (fun _ => p) σ (a,i)).symm)).symm
  rw [pairZ,pairZ,d,d]

theorem fixed_read (m : ℕ) (g : Cell.Spin → ℝ) : central (readOp (Fin m) g) := by
  intro p i j
  simp only [readOp,diagonal_apply,(config _).injective.eq_iff,pair_read]

theorem fixed_unit (m : ℕ) (w : Letter) : central (op (Fin m) w) := by
  intro p i j
  simp only [op,group,Matrix.smul_apply,Matrix.sum_apply]
  refine congrArg ((size (Fin m))⁻¹ • ·) ?_
  exact (Fintype.sum_equiv p _ _ (fun x => (single_entry (fun _ => p)
    (w.1,x) (unitM w.2.1 w.2.2) i j).symm)).symm

theorem fixed_rotate (m : ℕ) (R : ℝ) (a : Bool) : central (Phase.rotate (Fin m) R a) := by
  intro p i j
  simp only [Phase.rotate,Matrix.smul_apply,Matrix.add_apply,fixed_unit m _ p i j]

theorem fixed_power {A : TestOp m} (a : central A) (n : ℕ) : central (A^n) := by
  induction n with
  | zero => rw [pow_zero];exact center_one
  | succ n ih =>
    rw [pow_succ]
    exact fun p => (ih p).mul (a p)

theorem fixed_term (m : ℕ) (R : ℝ) (a : Color) (n : ℤ) :
    central (Phase.term (Fin m) R a n) := by
  rw [Phase.term]
  split
  · exact fixed_read m _
  split
  · exact fixed_power (fixed_rotate m R _) _
  exact fun _ _ _ => rfl

theorem fixed_color (m : ℕ) (R : ℝ) (a : Color) : central (insertColor (Fin m) R a) := by
  intro p i j
  simp only [insertColor,Matrix.sum_apply,fixed_term m R a _ p i j]

def letterOf (r : Visit X) : Letter := (r.x.1,r.s,r.r)
def flux (z : List (Visit X)) := -Moment.total (z.map letterOf)

omit [Fintype X] [DecidableEq X] in
theorem flux_size (z : List (Visit X)) : (flux z).natAbs ≤ z.length := by
  simpa only [flux,Int.natAbs_neg,List.length_map] using total_size (z.map letterOf)

theorem incident_charge (r : Visit X) :
    Shifts (spinUnit r.x r.y r.s r.r r.u r.v) (grade (letterOf r)) := by
  unfold spinUnit
  split
  · exact single_shift (letterOf r) r.x.2
  intro i j h
  exact (h rfl).elim

theorem cell_neutral [Nonempty X] (h b : ℝ) :
    Shifts (kernel (completeCell X h) b) 0 := by
  have p := mul_pos (size_pos X) J_pos
  have k := heat_neutral X (h / (size X * J)) b
  rw [cell,mul_div_cancel₀ _ p.ne'] at k
  exact k

theorem event_charge [Nonempty X] (h : ℝ) (z : List (Visit X)) :
    Shifts (z.map (insertSpin (fun _ => 1) h)).prod (Moment.total (z.map letterOf)) := by
  induction z with
  | nil => exact unit_shift X
  | cons r z ih =>
    have d := ((cell_neutral (X:=X) h r.dt).mul (incident_charge r)).mul ih
    rw [zero_add] at d
    rw [List.map_cons,List.map_cons,List.prod_cons,total_cons]
    exact d

end T5
end HH
