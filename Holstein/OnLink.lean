module

public import Holstein.ThermalSlide
public import Holstein.Protocol

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro


open EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]


def tip (a : Bool) (e : Edge X) := if a then e.2 else e.1
def Local (e : Edge X) (M : Op (Spins X)) :=
  ∀ a x, x ≠ tip a e → ∀ A : Op Bool, Commute M (loc (a,x) A)

variable {e : Edge X} {L M : Op (Spins X)}

theorem Local.add (l : Local e L) (m : Local e M) : Local e (L+M) :=
  fun a x h A => (l a x h A).add_left (m a x h A)
theorem Local.sub (l : Local e L) (m : Local e M) : Local e (L-M) :=
  fun a x h A => (l a x h A).sub_left (m a x h A)
theorem Local.mul (l : Local e L) (m : Local e M) : Local e (L*M) :=
  fun a x h A => (l a x h A).mul_left (m a x h A)
theorem Local.scale (l : Local e L) (s : ℝ) : Local e (s • L) :=
  fun a x h A => by
    unfold Commute SemiconjBy
    rw [smul_mul_assoc,mul_smul_comm,(l a x h A).eq]
theorem Local.flip (l : Local e L) : Local e (-L) :=
  fun a x h A => (l a x h A).neg_left
theorem Local.bracket (l : Local e L) (m : Local e M) : Local e (br L M) :=
  (l.mul m).sub (m.mul l)

theorem tip_local (e : Edge X) (b : Bool) (B : Op Bool) :
    Local e (loc (b,tip b e) B) := by
  intro a x h A
  exact loc_comm (by rintro k;obtain ⟨rfl,q⟩ := Prod.mk.inj k;exact h q.symm) B A

theorem local_tensor (e : Edge X) (A B : Op Bool) : Local e (bond e (tensor A B)) := by
  rw [tensor_on]
  exact (tip_local e false A).mul (tip_local e true B)

theorem local_gain (e : Edge X) : Local e (bond e recovery) := by
  simp only [kernel_local,bond_add,bond_smul,bond_one]
  have t : Local e 1 := fun _ _ _ _ => Commute.one_left _
  exact ((t.scale _).add ((local_tensor e _ _).scale _)).add
    (((local_tensor e _ _).add (local_tensor e _ _)).scale _)

def link (e : Edge X) (h : ℝ) := -bond e recovery -
    (J*h) • (loc (left e) zOp + loc (right e) zOp)

theorem local_link (e : Edge X) (h : ℝ) : Local e (link e h) :=
  (local_gain e).flip.sub (((tip_local e false zOp).add (tip_local e true zOp)).scale _)

theorem z_bnd : Bnd zOp 1 := Bnd.diag zero_le_one (by simp)
theorem u_bnd : Bnd raising 1 := unitM_bound ..

theorem gain_bnd : Bnd recovery 6 := by
  rw [kernel_local]
  refine (((Bnd.one.smul _).add ((z_bnd.tensor' z_bnd).smul _)).add
    (((u_bnd.tensor' u_bnd.T).add (u_bnd.T.tensor' u_bnd)).smul _)).mono ?_
  have d : 0 < Δ := zero_lt_one.trans Δ_gt
  have j := J_pos
  rw [abs_neg,abs_of_pos (mul_pos d j),abs_of_pos (by positivity : 0 < 2*J)]
  linarith [Z8.anisotropy,Z8.J_lt]

theorem link_bound (e : Edge X) {h : ℝ} (v : |h| ≤ Δ) : Bnd (link e h) 8 := by
  refine ((gain_bnd.bond' _).neg.sub (((z_bnd.loc' _).add (z_bnd.loc' _)).smul _)).mono ?_
  rw [abs_mul,abs_of_pos J_pos]
  linarith [mul_le_mul_of_nonneg_left v J_pos.le,Z8.anisotropy]

end Transport
end HH
