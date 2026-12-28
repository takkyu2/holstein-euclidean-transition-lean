module

public import Holstein.PortSelect
public import Holstein.ColorCov
public import Holstein.BareBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter} {c h R : ℝ}
    {M : Op (Spins (Fin m))} {x : Fin k → Fin m}


def score (t : Fin k → ℝ) (v : Fin k → Letter) : Visits :=
  List.ofFn fun i => (t i,v i)

def idle (t : Fin k → ℝ) := 1-(List.ofFn t).sum

theorem bare (t : Fin k → ℝ) (v : Fin k → Letter) : bareList (score t v) = List.ofFn v := by
  rw [bareList,score,List.map_ofFn];rfl

theorem wait (t : Fin k → ℝ) (v : Fin k → Letter) : rest (score t v) = idle t := by
  rw [rest,score,List.map_ofFn];rfl

theorem start_time (t : Fin k → ℝ) (v : Fin k → Letter) :
    start (score t v) = Mesh.initial (List.ofFn t) := by
  cases k with
  | zero => rfl
  | succ k => simp only [score,List.ofFn_succ,start,Mesh.initial]

theorem playable (j : Mesh.legal (List.ofFn t)) (v : Fin k → Letter) :
    Legal (score t v) := by
  refine ⟨by rw [wait,idle];exact sub_nonneg.mpr j.1,?_⟩
  intro b w
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp w
  exact j.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

def unit (a : Letter) (j : Fin m) := loc (a.1,j) (unitM a.2.1 a.2.2)
def pause (m : ℕ) (c h t : ℝ) := kernel (cell (Fin m) h) (spinBeta (Fin m) c * t)
def forward (c h : ℝ) (t : Fin k → ℝ) (v : Fin k → Letter) (x : Fin k → Fin m) :=
  (List.ofFn fun i => pause m c h (t i) * unit (v i) (x i)).prod
def raw (c h : ℝ) (M : Op (Spins (Fin m))) (t : Fin k → ℝ)
    (v : Fin k → Letter) (x : Fin k → Fin m) :=
  trace (pause m c h (idle t) * M * forward c h t v x) /
    Macro.part (cell (Fin m) h) (spinBeta (Fin m) c)

theorem raw_mean (c h : ℝ) (M : Op (Spins (Fin m))) (t : Fin k → ℝ) (v : Fin k → Letter) :
    univ.expect (raw c h M t v) = chrono c h M (score t v) := by
  unfold raw forward
  rw [← expect_div,trace_mean,← mul_expect,
    ordered_mean (fun i j => pause m c h (t i) * unit (v i) j),chrono,wait]
  simp only [evolve,agenda,score,List.map_ofFn,Function.comp_def,op,group_expect,
    ← mul_expect,unit,pause]

end Port
end HH
