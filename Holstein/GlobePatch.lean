module

public import Holstein.GlobeSettle

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} {x y z : Sites d L}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
variable {A B C D : Finset (Roads d L)} {H : Glow.Field d L} {W : Glow.Field d L → ℝ}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}
variable {N : ℕ} {b : Bool} [NeZero L]

structure Patch (A : Finset (Roads d L)) (l : List (Sites d L))
    (F G : Glow.Field d L) (U : Glow.Field d L → ℝ) : Prop where
  sep : Separates A U
  sub : layer l ≤ spanOn A
  f : F ∈ spanOn A
  g : G ∈ spanOn A
  nd : l.Nodup
  miss : ∃ z, z ∉ l

variable (a : Patch A l F G U) (p : Reserve I k m P B δ U) (h : flat univ ≤ I)

include a in
theorem Patch.indep : basis (poles l) := a.miss.elim fun _ t => proper a.nd t

include a p h in
theorem Patch.ready (b : Bool) : allowed (poles l) (offer k F G U b) :=
  (((p.move (turn F b) (turn G b)).profile.rigid ((layer_le l _).trans h)).law le_rfl a.indep).1

include a p h in
theorem Patch.changes (b : Bool) :
    Near A U (restore (poles l) k (offer k F G U b)) :=
  (a.sep.near k (turn_mem a.f b) (turn_mem a.g b)).trans
    ((a.sep.move k (turn F b) (turn G b)).replace a.sub (a.ready p h b) k)

include a p h in
theorem Patch.locality : Near A U (settle l k F G U) :=
  near_unite (a.changes p h)

include a p h in
theorem Patch.cost (j : A ⊆ C) (u : 0 ≤ R₀) (e : Lip (spanOn C) (base k) U R₀)
    (b : Bool) : Lip (spanOn C) (base k) (restore (poles l) k (offer k F G U b))
      (R₀+k*(‖F‖+‖G‖)) := by
  have y : 0 ≤ k := by linarith only [p.err,p.allowance,p.strong]
  have r := e.drift_of y (turn F b) (turn G b)
  simp only [turn_norm] at r
  exact r.restore_of (by positivity) (a.ready p h b) (a.sub.trans (span_in j))

include a p h in
theorem Patch.cost_settle (j : A ⊆ C) (u : 0 ≤ R₀) (e : Lip (spanOn C) (base k) U R₀) :
    Lip (spanOn C) (base k) (settle l k F G U) (R₀+k*(‖F‖+‖G‖)) :=
  soft (a.cost p h j u e)

end Globe
end HH
