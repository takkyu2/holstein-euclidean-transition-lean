module

public import Holstein.Macroscopic
public import Holstein.Iterated

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

inductive Gap
  | brief (u : ℝ)
  | extended (b u : ℝ)

def Gap.valid : Gap → Prop
  | .brief u => 0 < u
  | .extended b u => 0 < b ∧ 0 ≤ u

def Gap.time (t : ℝ) : Gap → ℝ
  | .brief u => u
  | .extended b u => b/t^2-u

theorem Gap.positive {g : Gap} (a : g.valid) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g.time t := by
  cases g with
  | brief u => exact Eventually.of_forall fun _ => a
  | extended b u =>
    have e : 0 < b ∧ 0 ≤ u := a
    filter_upwards [(cold e.1).eventually (eventually_gt_atTop u)] with t h
    exact sub_pos.mpr h

abbrev Plan (X : Type) := Gap × Bool × COp (Infinity X)

variable {X : Type} [Fintype X] [DecidableEq X] {w : Edge X → ℝ}
    {D h b u : ℝ}

def realize (t : ℝ) (x : Plan X) : Event X := (x.1.time t,x.2)

def Sound (x : Plan X) := x.1.valid ∧ ∀ k, UnitBound (slice k (realize 1 x)).2.2

def result (w : Edge X → ℝ) (t h : ℝ) (q : List (Plan X)) :=
  full w t (t^2*h) (q.map (realize t))

def limitMatrix (w : Edge X → ℝ) (h : ℝ) (k : ℕ) : Gap → Op (Basis X k)
  | .brief u => kernel (base X k) u
  | .extended b _ => condensed w h b k

def term (w : Edge X → ℝ) (h : ℝ) (k : ℕ) (x : Plan X) :=
  complexify (limitMatrix w h k x.1) * insertion k (realize 1 x)

def leading (w : Edge X → ℝ) (h : ℝ) (q : List (Plan X)) (k : ℕ) :=
  trace (q.map (term w h k)).prod

def projectedTrace (w : Edge X → ℝ) (h : ℝ) (q : List (Plan X)) :=
  limUnder atTop (leading w h q)

theorem simultaneous {q : List (Plan X)} (g : ∀ y ∈ q, Sound y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Regular (q.map (realize t)) := by
  induction q with
  | nil => exact Eventually.of_forall fun _ => by simp [Regular]
  | cons x q ih =>
    have a := g x (by simp)
    filter_upwards [Gap.positive (g:=x.1) a.1,ih (fun y hy => g y (List.mem_cons_of_mem _ hy))]
      with t ht h y hy
    rcases List.mem_cons.mp hy with rfl|r
    · exact ⟨ht,a.2⟩
    · exact h y r

variable [Nonempty X]

theorem evolution (hw : Budget w D) (h : ℝ) {g : Gap} (hg : g.valid) :
    Close joint (fun p => complexify (kernel (microMat w h p) (g.time p.1)))
      (fun p => complexify (limitMatrix w h p.2 g)) := by
  cases g with
  | brief u => exact short hw h (u:=u) hg
  | extended b u =>
    change 0 < b ∧ 0 ≤ u at hg
    exact long hw h hg.1 hg.2

theorem inserted (hw : Budget w D) (h : ℝ) {x : Plan X} (a : Sound x) :
    Close joint (fun p => letter w p.1 (p.1^2*h) p.2 (realize p.1 x))
      (fun p => term w h p.2 x) := by
  have d : Close joint (fun p => insertion p.2 (realize 1 x))
      (fun p => insertion p.2 (realize 1 x)) := Close.same fun p => accepted _ (a.2 p.2)
  exact (evolution hw h a.1).mul d

end Word
end HH
