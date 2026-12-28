module

public import Holstein.PrefixTime

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

abbrev Visits := List (ℝ × Letter)
def rest (q : Visits) := 1 - (q.map Prod.fst).sum
def Legal (q : Visits) := 0 ≤ rest q ∧ ∀ v ∈ q, 0 < v.1
def agenda (X : Type) [Fintype X] [DecidableEq X] (q : Visits) :=
  q.map fun x => (x.1,op X x.2)
def withGap (X : Type) [Fintype X] [DecidableEq X] (q : Visits) :=
  agenda X q ++ [(rest q,(1:Op (Spins X)))]
def start (q : Visits) := match q with
  | [] => 1
  | x::_ => x.1
def bareList (q : Visits) := q.map Prod.snd
def chrono (c h : ℝ) (M : Op (Spins X)) (q : Visits) :=
  let H := cell X h
  trace (kernel H (spinBeta X c * rest q) * M * evolve H (spinBeta X c) (agenda X q)) /
    Macro.part H (spinBeta X c)

variable {q : Visits}

theorem start_pos (d : Legal q) : 0 < start q := by
  cases q with
  | nil => exact zero_lt_one
  | cons x q => exact d.2 _ (List.mem_cons_self ..)

theorem head_step (X : Type) [Fintype X] [DecidableEq X] (q : Visits)
    (a : ℝ × Op (Spins X)) (t : Schedule (Spins X)) (f : withGap X q = a::t) :
    start q ≤ a.1 := by
  cases q with
  | nil =>
    simp only [withGap,agenda,List.map_nil,List.nil_append,List.cons.injEq] at f
    rw [← f.1];simp [start,rest]
  | cons x l =>
    simp only [withGap,agenda,List.map_cons,List.cons_append,List.cons.injEq] at f
    rw [← f.1];exact le_rfl

theorem withGap_regular (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (v : |h| ≤ Δ) (s : Legal q) : Regular (cell X h) 32 (withGap X q) := by
  refine regular_cap ?_ (by norm_num) s.1
  intro y hy
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp hy
  exact ⟨(s.2 _ k).le,op_bound X x.2,group_double X x.2.1 (unitM_bound ..) v⟩

theorem chrono_uniform [Nonempty X] (v : |h| ≤ Δ) (s : Legal q) (b : Bnd M 1)
    (hc : 0 < c) {T : ℝ} (p : 0 ≤ T) (e : 4*exp (1+T)*(spinBeta X c * 32) ≤ 1) :
    |chrono c h M q - reading X c h (M * eval X (bareList q))| ≤
      (q.length+1:ℝ) * error T (start q) := by
  have u : ((withGap X q).map Prod.fst).sum = 1 := by
    rw [withGap,duration_cap]
    simp [agenda,Function.comp_def,rest]
  have a : (cell X h)ᵀ = cell X h := spin_sym ..
  have k := move_prefix a (complete a) p
    (show 0 ≤ spinBeta X c from div_nonneg hc.le (mul_pos (size_pos X) J_pos).le) (withGap_regular X v s) u e b
    (head_step X q)
  rw [withGap,extra_time,extra_static,trace_mul_cycle,List.length_append,List.length_singleton,
    Nat.cast_add,Nat.cast_one,show (agenda X q).length = q.length by simp [agenda],
    show static (agenda X q) = eval X (bareList q) by simp [static,agenda,bareList,eval,
      Function.comp_def]] at k
  rw [trace_mul_comm] at k
  simp only [chrono,reading,← sub_div,abs_div,abs_of_pos (part_pos ..)]
  refine (div_le_iff₀ (part_pos ..)).mpr ?_
  rw [Matrix.mul_assoc, _root_.mul_assoc (q.length+1:ℝ),Macro.part]
  exact k

end Moment
end HH
