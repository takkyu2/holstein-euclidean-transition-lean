module

public import Holstein.LinkSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro


open EndTrace
variable {X : Type} [Fintype X] [DecidableEq X]


theorem br_bound {I : Type} [Fintype I] {A B : Op I} {a b : ℝ}
    (p : Bnd A a) (q : Bnd B b) : Bnd (br A B) (2*a*b) :=
  ((p.mul q).sub (q.mul p)).mono (by linarith)

theorem double_local {e : Edge X} {M : Op (Spins X)} (q : Local e M) (b : Bool) (A : Op Bool) :
    double M (group X b A) =
      ((size X)⁻¹ * (size X)⁻¹) • double M (loc (b,tip b e) A) := by
  rw [double,double,group_T,local_sum q,br_smulR,
    local_swapped (q.bracket (tip_local e b A)),smul_smul,loc_T]

theorem group_double (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (b : Bool) {A : Op Bool} {h : ℝ} (p : Bnd A 1) (v : |h| ≤ Δ) :
    Bnd (double (completeCell X (size X * J * h)) (group X b A)) 32 := by
  have y (e : Edge X) : Bnd (double (link e h) (group X b A))
      (|((size X)⁻¹ * (size X)⁻¹)| * (2*1*(2*8*1))) := by
    rw [double_local (local_link e h)]
    exact (br_bound (p.loc' _).T (br_bound (link_bound _ v) (p.loc' _))).smul _
  rw [links,double,br_sumL,br_sumR]
  refine (Bnd.sum (s:=univ) (fun e _ => y e)).mono ?_
  have n := size_pos X
  rw [sum_const,nsmul_eq_mul,card_univ,abs_of_pos (by positivity : 0 < (size X)⁻¹ * (size X)⁻¹)]
  have u : (Fintype.card (Edge X) : ℝ) = size X ^ 2 := by simp [Edge,size,sq]
  rw [u]
  apply le_of_eq
  field_simp
  ring

def Atom (X : Type) [Fintype X] [DecidableEq X] (M : Op (Spins X)) :=
  ∃ b A, Bnd A 1 ∧ M = group X b A

def UnitTimes (X : Type) [Fintype X] [DecidableEq X] (q : Schedule (Spins X)) :=
  (q.map Prod.fst).sum = 1 ∧ ∀ x ∈ q, 0 ≤ x.1 ∧ Atom X x.2

theorem clean_times [Nonempty X] {h : ℝ} (v : |h| ≤ Δ)
    {q : Schedule (Spins X)} (s : UnitTimes X q) :
    Regular (completeCell X (size X * J * h)) 32 q := by
  intro x hx
  obtain ⟨p,b,A,a,e⟩ := s.2 x hx
  rw [e]
  exact ⟨p,group_bound _ _ a,group_double X b a v⟩

end Transport
end HH
