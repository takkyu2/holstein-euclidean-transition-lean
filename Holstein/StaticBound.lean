module

public import Holstein.FlatGram

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

theorem symbol_cont (i : Letter) : Continuous (symbol i) := by
  rcases i with ⟨a,b,d⟩
  unfold symbol pick
  cases a <;> cases b <;> cases d <;> simp <;> fun_prop

theorem mono_cont (p : Text) : Continuous (mono p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    exact (symbol_cont a).mul ih

theorem sym_bound (i : Letter) {p : Point} (b : p ∈ states) : |symbol i p| ≤ 1 := by
  have u : Cell.Valid (pick i.1 p) := by
    unfold pick
    split
    · exact b.2
    exact b.1
  unfold symbol
  dsimp only
  split
  · have t : |sign i.2.1 * (pick i.1 p).1| ≤ 1 := by
      rw [abs_mul,sign_abs,one_mul,abs_le]; exact u.fst
    rw [abs_le] at *
    constructor <;> linarith [t.1,t.2]
  rw [abs_le]
  constructor <;> linarith [u.snd.1,u.snd.2]

theorem mono_cons (a : Letter) (p : Text) (u : Point) :
    mono (a::p) u = symbol a u * mono p u := by simp [mono]

theorem mono_bound (p : Text) {u : Point} (k : u ∈ states) : |mono p u| ≤ 1 := by
  induction p with
  | nil => simp [mono]
  | cons a p ih =>
    rw [mono_cons,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sym_bound a k)).trans ih

theorem sq_le_two [Nonempty X] (e : Bool) (i : GroupState X) : |sqAmp e i| ≤ 2 := by
  have n : 1 ≤ size X := by
    unfold size; exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty X)
  have d := (in_disk i).snd
  have b := (amp_bound e i).trans ((div_le_one (size_pos _)).mpr n)
  have k : |((bloch i).2/2)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [d.1,d.2]
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp b).1,(abs_le.mp k).1],
    by linarith [(abs_le.mp b).2,(abs_le.mp k).2]⟩)

def Evaluates (p : Text) := ∃ C : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X],
    ∃ f : Vec (Double X), see (eval X p) = diagonal f ∧
      ∀ i, |f i - mono p (point i)| ≤ C / size X

theorem of_chunks {p : Text} (s : Chunks p) : Evaluates p := by
  induction s with
  | nil =>
    refine ⟨0,fun X _ _ _ => ⟨fun _ => 1,?_,?_⟩⟩
    · rw [show eval X [] = 1 from rfl,see_one,diagonal_one]
    · simp [mono]
  | @flat a b p _ ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨C,fun X _ _ _ => ?_⟩
    obtain ⟨f,g,d⟩ := h X
    rw [eval_cons,see_mul,see_flat,g,diagonal_mul_diagonal]
    refine ⟨_,rfl,fun i => ?_⟩
    rw [mono_cons,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (sym_bound _ ⟨in_disk _,in_disk _⟩)).trans (d i)
  | @pair a p _ ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨2*C+1,fun X _ _ _ => ?_⟩
    obtain ⟨f,g,d⟩ := h X
    rw [eval_cons,eval_cons,← Matrix.mul_assoc,see_mul,see_pair,g,diagonal_mul_diagonal]
    refine ⟨_,rfl,fun i => ?_⟩
    rw [mono_cons,mono_cons,← mul_assoc (symbol ..),pair_symbol]
    refine (abs_sub_le _ (sqAmp a i.1 * mono p (point i)) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,add_div,mul_div_assoc]
    exact add_le_add (mul_le_mul (sq_le_two _ _) (d i) (abs_nonneg _) (by norm_num))
      ((mul_le_of_le_one_right (abs_nonneg _) (mono_bound p ⟨in_disk _,in_disk _⟩)).trans
        (amp_bound _ _))

end Moment
end HH
