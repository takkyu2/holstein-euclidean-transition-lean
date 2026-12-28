module

public import Holstein.Entropy

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {A B : Spin} {D c h : ℝ}

theorem len_sq (A : Spin) : len A ^ 2 = A.1 ^ 2 + A.2 ^ 2 :=
  sq_sqrt (by positivity)

theorem len_nonneg (A : Spin) : 0 ≤ len A := sqrt_nonneg _

theorem Valid.len_le (ha : Valid A) : len A ≤ 1 :=
  sqrt_le_iff.mpr ⟨by norm_num,by simpa using ha.2⟩

theorem Valid.fst (ha : Valid A) : A.1 ∈ Icc (-1:ℝ) 1 :=
  ⟨by nlinarith [ha.2,sq_nonneg A.2],by nlinarith [ha.2,sq_nonneg A.2]⟩

theorem Valid.snd (ha : Valid A) : A.2 ∈ Icc (0:ℝ) 1 :=
  ⟨ha.1,by nlinarith [ha.2,sq_nonneg A.1]⟩

theorem Valid.ent (ha : Valid A) : entropy (len A) ∈ Icc 0 1 :=
  entropy_bound (len_nonneg A) ha.len_le

theorem valid_pole {u : ℝ} (h : u ∈ Icc (-1:ℝ) 1) : Valid (pole u) := by
  simp only [Valid,pole]
  constructor <;> nlinarith [h.1,h.2]

theorem len_pole (u : ℝ) : len (pole u) = |u| := by simp [len,pole,sqrt_sq_eq_abs]

theorem disk_compact : IsCompact {A : Spin | Valid A} := by
  refine (isCompact_Icc (a:=((-1,0) : Spin)) (b:=(1,1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (by fun_prop : Continuous fun A : Spin => A.1^2 + A.2^2) continuous_const)
  intro A ha
  change Valid A at ha
  exact ⟨⟨ha.fst.1,ha.1⟩,⟨ha.fst.2,ha.snd.2⟩⟩

theorem len_cont : Continuous len := by unfold len; fun_prop

theorem free_cont (D c h : ℝ) : Continuous (fun p : Spin × Spin => freeCell D c h p.1 p.2) := by
  have f := entropy_cont
  have g := len_cont
  unfold freeCell
  fun_prop

theorem exists_minimum (D c h : ℝ) : ∃ A B, Minimizes D c h A B := by
  have n : Set.Nonempty {A : Spin | Valid A} := ⟨pole 1,valid_pole (by constructor <;> norm_num)⟩
  obtain ⟨⟨A,B⟩,hab,q⟩ := (disk_compact.prod disk_compact).exists_isMinOn (n.prod n)
    (free_cont D c h).continuousOn
  exact ⟨A,B,hab.1,hab.2,fun X Y hx hy => q (a:=(X,Y)) ⟨hx,hy⟩⟩

theorem free_symm (D c h : ℝ) (A B : Spin) :
    freeCell D c h A B = freeCell D c h B A := by unfold freeCell; ring

theorem Minimizes.swap (m : Minimizes D c h A B) : Minimizes D c h B A :=
  ⟨m.2.1,m.1,fun X Y hX hY => (free_symm ..).le.trans (m.2.2 X Y hX hY)⟩

theorem Minimizes.le_pole (m : Minimizes D c h A B) : freeCell D c h A B ≤ -D := by
  refine (m.2.2 (pole 1) (pole (-1)) (valid_pole (by constructor <;> norm_num))
    (valid_pole (by constructor <;> norm_num))).trans_eq ?_
  simp [freeCell,entropy_one,pole,len]

def field (D h : ℝ) (B : Spin) : Spin := (h-D*B.1,B.2)
def dot (A B : Spin) := A.1*B.1 + A.2*B.2

theorem field_form (D c h : ℝ) (A B : Spin) :
    freeCell D c h A B = -dot A (field D h B) - h*B.1 -
      (entropy (len A) + entropy (len B))/c := by
  unfold freeCell dot field
  ring

theorem dot_le (A B : Spin) : dot A B ≤ len A * len B := by
  have h : (len A * len B)^2 - dot A B ^ 2 = (A.1*B.2-A.2*B.1)^2 := by
    rw [mul_pow,len_sq,len_sq]
    unfold dot
    ring
  nlinarith [sq_nonneg (A.1*B.2-A.2*B.1),mul_nonneg (len_nonneg A) (len_nonneg B)]

theorem dot_eq (e : dot A B = len A * len B) :
    len B * A.1 = len A * B.1 ∧ len B * A.2 = len A * B.2 := by
  have h : (len B * A.1 - len A * B.1)^2 + (len B * A.2 - len A * B.2)^2 = 0 := by
    unfold dot at e
    linear_combination -len B ^ 2 * len_sq A - len A ^ 2 * len_sq B - 2*len A*len B*e
  exact ⟨by nlinarith [sq_nonneg (len B * A.2 - len A * B.2)],
    by nlinarith [sq_nonneg (len B * A.1 - len A * B.1)]⟩

theorem spin_trial (hc : 0 < c) (hb : 0 < len B) (ht : 0 ≤ B.2) :
    ∃ A : Spin, Valid A ∧ len A = tanh (c*len B) ∧ dot A B = len A * len B := by
  let r := tanh (c*len B)
  have hr : 0 < r := hyp_pos (mul_pos hc hb)
  let A : Spin := (r*B.1/len B,r*B.2/len B)
  have h : A.1^2 + A.2^2 = r^2 := by
    dsimp only [A]
    field_simp
    exact (len_sq B).symm
  have e : len A = r := by rw [len,h,sqrt_sq hr.le]
  refine ⟨A,⟨div_nonneg (mul_nonneg hr.le ht) hb.le,?_⟩,e,?_⟩
  · rw [h]
    nlinarith [show r < 1 from tanh_lt_one _]
  rw [e]
  unfold dot
  dsimp only [A]
  field_simp
  exact (len_sq B).symm

end Cell
end HH
