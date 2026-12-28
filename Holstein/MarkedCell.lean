module

public import Holstein.Covariance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {m k : ℕ}

abbrev TestOp (m : ℕ) := Op (Spins (Fin m))

def specify (z : Visit Unit) (i : Fin m) : Visit (Fin m) :=
  ⟨(z.x.1,i),(z.y.1,i),z.s,z.r,z.u,z.v,z.dt,z.loss,z.lag⟩

def schedule (z : Fin k → Visit Unit) (x : Fin k → Fin m) :=
  List.ofFn fun j => specify (z j) (x j)

theorem schedule_valid {z : Fin k → Visit Unit} (v : ∀ j, (z j).valid)
    (x : Fin k → Fin m) : ∀ y ∈ schedule z x, Visit.valid y := by
  intro y hy
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  exact v j

theorem rearrange (z : Fin k → Visit Unit) (x : Fin k → Fin m) (p : Equiv.Perm (Fin m)) :
    schedule z (p ∘ x) = (schedule z x).map (move (fun _ => p)) := by
  rw [schedule,schedule,List.map_ofFn]
  rfl

def response (h b : ℝ) (B : TestOp m) (z : Fin k → Visit Unit) (x : Fin k → Fin m) :=
  normObservable h b B (schedule z x)

def central (B : TestOp m) : Prop :=
  ∀ p, Cov (config (fun _ => p)) B B

theorem symmetry (h b : ℝ) {B : TestOp m} (e : central B) (z : Fin k → Visit Unit) :
    Mark.Symmetric (response h b B z) := by
  intro p x
  rw [response,rearrange,relabel _ _ _ (e p)]
  rfl

theorem estimates [NeZero m] (h : ℝ) {b : ℝ} (hb : 0 ≤ b) {B : TestOp m} (e : central B)
    (a : Bnd B 1) {z : Fin k → Visit Unit} (v : ∀ j, (z j).valid) :
    univ.expect (fun x => ‖response h b B z x - univ.expect (response h b B z)‖^2) ≤
      8*Mark.collision k m := by
  have q := Mark.mean_square (symmetry h b e z) (C:=1)
    (fun x => unit_observable h hb a (schedule_valid v x))
  simpa only [one_pow,mul_one,Fintype.card_fin] using q

def touched (h b : ℝ) (B : Fin m → TestOp m) (z : Fin k → Visit Unit)
    (x : Option (Fin k) → Fin m) :=
  response h b (B (x none)) z (x ∘ some)

def mobile (B : Fin m → TestOp m) : Prop :=
  ∀ (p : Equiv.Perm (Fin m)) i, Cov (config (fun _ => p)) (B i) (B (p i))

theorem with_source (h b : ℝ) {B : Fin m → TestOp m} (e : mobile B) (z : Fin k → Visit Unit) :
    Mark.Symmetric (touched h b B z) := by
  intro p x
  change normObservable h b (B (p (x none))) (schedule z (p ∘ (x ∘ some))) = _
  rw [rearrange,relabel _ _ _ (e p _)]
  rfl

theorem fixed_label [NeZero m] (h : ℝ) {b : ℝ} (hb : 0 ≤ b) {B : Fin m → TestOp m}
    (e : mobile B) (a : ∀ i, Bnd (B i) 1) {z : Fin k → Visit Unit} (v : ∀ j, (z j).valid)
    (i : Fin m) :
    univ.expect (fun x => ‖response h b (B i) z x - univ.expect (touched h b B z)‖^2) ≤
      8*Mark.collision (k+1) m := by
  have q := Mark.pinned_mean_square (with_source h b e z) (C:=1)
    (fun x => unit_observable h hb (a _) (schedule_valid v _)) i
  simp only [one_pow,mul_one,Fintype.card_fin] at q
  exact q

end EndTrace
end HH
