module

public import Holstein.CellSites
public import Holstein.SharedTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {I : Type} [Fintype I]

def Cov (e : Equiv.Perm I) (A B : Op I) := ∀ i j, B (e i) (e j) = A i j

theorem Cov.mul {e : Equiv.Perm I} {A B P Q : Op I}
    (a : Cov e A B) (b : Cov e P Q) : Cov e (A*P) (B*Q) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ (fun k => by rw [a,b])).symm

omit [Fintype I] in
theorem Cov.one [DecidableEq I] (e : Equiv.Perm I) : Cov e 1 1 := by
  intro i j
  simp only [Matrix.one_apply,e.injective.eq_iff]

theorem Cov.tr {e : Equiv.Perm I} {A B : Op I} (a : Cov e A B) :
    trace B = trace A := (Fintype.sum_equiv e _ _ (fun i => (a i i).symm)).symm

variable {X : Type} [Fintype X] [DecidableEq X] (ρ : Bool → Equiv.Perm X)

def move (z : Visit X) : Visit X := {z with x := site ρ z.x,y := site ρ z.y}

omit [Fintype X] [DecidableEq X] in
theorem weights_move (l : List (Visit X)) : weights (l.map (move ρ)) = weights l := by
  rw [weights,List.map_map]; rfl

theorem one_move (z : Visit X) : Cov (config ρ)
    (spinUnit z.x z.y z.s z.r z.u z.v)
    (spinUnit (site ρ z.x) (site ρ z.y) z.s z.r z.u z.v) := by
  intro i j
  simp only [spinUnit,(site ρ).injective.eq_iff]
  split
  · exact single_entry ..
  · rfl

theorem all_move (h : ℝ) (l : List (Visit X)) : Cov (config ρ)
    (l.map (insertSpin (fun _ => 1) h)).prod
    ((l.map (move ρ)).map (insertSpin (fun _ => 1) h)).prod := by
  induction l with
  | nil => exact Cov.one _
  | cons z l ih =>
    simp only [List.map_cons,List.prod_cons]
    have p : Cov (config ρ) (kernel (completeCell X h) z.dt) (kernel (completeCell X h) z.dt) :=
      same_heat ρ h _
    exact (p.mul (one_move ρ z)).mul ih

def normObservable (h b : ℝ) (B : Op (Spins X)) (l : List (Visit X)) : ℂ :=
  ((observable (fun _ => 1) h B b l /
    Z (completeCell X h) (frame (completeCell X h)) (durationSpin b l):ℝ) : ℂ)

theorem relabel (h b : ℝ) {A B : Op (Spins X)} (g : Cov (config ρ) A B)
    (l : List (Visit X)) :
    normObservable h b B (l.map (move ρ)) = normObservable h b A l := by
  have p : Cov (config ρ) (kernel (completeCell X h) b) (kernel (completeCell X h) b) :=
    same_heat ρ h _
  have m : durationSpin b (l.map (move ρ)) = durationSpin b l := by
    rw [durationSpin,List.map_map]; rfl
  rw [normObservable,normObservable,m,observable,observable,weights_move]
  have r := ((p.mul g).mul (all_move ρ h l)).tr
  unfold completeCell at r
  rw [r]

theorem unit_observable (h : ℝ) {b : ℝ} (hb : 0 ≤ b) {B : Op (Spins X)}
    (g : Bnd B 1) {l : List (Visit X)} (s : ∀ z ∈ l, Visit.valid z) :
    ‖normObservable h b B l‖ ≤ 1 := by
  rw [normObservable,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (Z_pos ..),
    div_le_iff₀ (Z_pos ..),one_mul]
  exact uniform _ h B g b hb s

end EndTrace
end HH
