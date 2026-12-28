module

public import Holstein.Letters

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace


variable {p q r : Text}

def Cost (p q : Text) := ∃ C : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X],
  Bnd (eval X p - eval X q) (C / size X)

theorem perm_cost (w : p.Perm q) : Cost p q := by
  induction w with
  | nil =>
    refine ⟨0,fun X _ _ _ => ?_⟩
    rw [sub_self,zero_div];exact Bnd.zero
  | cons a _ ih =>
    obtain ⟨C,g⟩ := ih
    refine ⟨C,fun X _ _ _ => ?_⟩
    rw [eval_cons,eval_cons,← mul_sub]
    simpa only [one_mul] using (op_bound X a).mul (g X)
  | swap a b l =>
    refine ⟨2,fun X _ _ _ => ?_⟩
    simp only [eval_cons,← Matrix.mul_assoc,← sub_mul]
    simpa only [mul_one,br] using (op_comm X b a).mul (eval_bound X l)
  | trans v w ih jh =>
    obtain ⟨C,g⟩ := ih
    obtain ⟨D,k⟩ := jh
    refine ⟨C+D,fun X _ _ _ => ?_⟩
    rw [add_div]
    simpa only [sub_add_sub_cancel] using (g X).add (k X)

def dis (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) := 1 / size X + skew X c h

def AtTrace (p q : Text) := ∃ C : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X],
  ∀ c h : ℝ, ∀ M : Op (Spins X), Bnd M 1 →
    |reading X c h (M * eval X p) - reading X c h (M * eval X q)| ≤ C * dis X c h

theorem AtTrace.permute (w : p.Perm q) : AtTrace p q := by
  obtain ⟨C,b⟩ := perm_cost w
  refine ⟨|C|,fun X _ _ _ c h M a => ?_⟩
  rw [← read_sub,← mul_sub]
  apply (read_norm (a.mul (b X)) _ _).trans
  have n := size_pos X
  rw [one_mul,dis,mul_add,← mul_div_assoc,mul_one]
  exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (le_abs_self _) n.le)
    (mul_nonneg (abs_nonneg _) (sqrt_nonneg _))

theorem AtTrace.trans (v : AtTrace p q) (w : AtTrace q r) : AtTrace p r := by
  obtain ⟨C,b⟩ := v
  obtain ⟨D,j⟩ := w
  refine ⟨C+D,fun X _ _ _ c h M a => ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ (reading X c h (M * eval X q)) _).trans
    (add_le_add (b X _ _ M a) (j X _ _ M a))

theorem AtTrace.cons (a : Letter) (v : AtTrace p q) : AtTrace (a::p) (a::q) := by
  obtain ⟨C,b⟩ := v
  refine ⟨C,fun X _ _ _ c h M d => ?_⟩
  rw [eval_cons,eval_cons,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact b X _ _ _ (by simpa only [mul_one] using d.mul (op_bound X a))

theorem AtTrace.tail (p : Text) (a : Letter) : AtTrace (p++[a]) (p++[canon a]) := by
  refine ⟨1,fun X _ _ _ c h M d => ?_⟩
  have k (f : Letter) : eval X [f] = op X f := by simp [eval]
  rw [eval_append,eval_append,k,k,← Matrix.mul_assoc,← Matrix.mul_assoc,one_mul,dis]
  exact le_add_of_nonneg_of_le (div_nonneg zero_le_one (size_pos X).le)
    (canon_right _ _ _ _ (by simpa only [mul_one] using d.mul (eval_bound X p)))

theorem common_side (p : Text) : AtTrace p (p.map canon) := by
  induction p with
  | nil => exact AtTrace.permute (List.Perm.refl _)
  | cons a p ih =>
    rw [List.map_cons]
    exact (AtTrace.permute (List.perm_append_comm (l₁:=[a]) (l₂:=p))).trans
      ((AtTrace.tail p a).trans
        ((AtTrace.permute (List.perm_append_comm (l₁:=[canon a]) (l₂:=p)).symm).trans
          (ih.cons _)))

end Moment
end HH
