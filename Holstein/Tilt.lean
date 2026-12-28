module

public import Holstein.Stationary

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D h k s r t c : ℝ} {A B : Spin}

def threshold (D h : ℝ) := h^2/(D^2-1)
def axisA (D h k : ℝ) := h*(D-k⁻¹)/(D^2-1)
def axisB (D h k : ℝ) := h*(D-k)/(D^2-1)

theorem solve_axes (hD : 1 < D) (hk : 0 < k)
    (a : k*A.1 = h-D*B.1) (b : (1/k)*B.1 = h-D*A.1) :
    A.1 = axisA D h k ∧ B.1 = axisB D h k := by
  have hd : 0 < D^2-1 := by nlinarith
  rw [one_div] at b
  constructor
  · rw [axisA, eq_div_iff hd.ne']
    linear_combination D*b - k⁻¹*a + A.1*inv_mul_cancel₀ hk.ne'
  rw [axisB,eq_div_iff hd.ne']
  linear_combination D*a - k*b + B.1*inv_mul_cancel₀ hk.ne'

theorem tilt_diff (hD : 1 < D) (h : ℝ) (hk : 0 < k) :
    axisB D h k ^ 2 - k^2 * axisA D h k ^ 2 = (1-k^2) * threshold D h := by
  have hd : 0 < D^2-1 := by nlinarith
  unfold axisA axisB threshold
  field_simp
  ring

theorem tilt_radii (hD : 1 < D) (hk : 0 < k) (a : A.1 = axisA D h k)
    (b : B.1 = axisB D h k) (p : k*A.2 = B.2) :
    threshold D h - len B ^ 2 = k^2 * (threshold D h - len A ^ 2) := by
  rw [len_sq,len_sq,a,b,← p]
  linear_combination -tilt_diff hD h hk

theorem tilt_value (hD : 1 < D) (hk : 0 < k) (a : A.1 = axisA D h k)
    (b : B.1 = axisB D h k) (p : k*A.2 = B.2) (c : ℝ) :
    freeCell D c h A B = -D * threshold D h + k * (threshold D h - len A ^ 2) -
      (entropy (len A) + entropy (len B))/c := by
  have hd : 0 < D^2-1 := by nlinarith
  have u : D*B.1 + k*A.1 = h := by
    rw [a,b,axisA,axisB]
    field_simp
    ring
  have v : h * B.1 = (D-k)*threshold D h := by
    rw [b,axisB,threshold]; ring
  unfold freeCell
  rw [len_sq,← p]
  linear_combination A.1*u - v

/-- At these radii the indicated polar angles are attainable. No limit at
the boundary of the disk is involved. -/
theorem make_tilt (hD : 1 < D) (hk : 0 < k) (hr : r ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
    (hp : axisA D h k ^ 2 < r ^ 2)
    (e : threshold D h - t^2 = k^2 * (threshold D h - r^2)) (c : ℝ) :
    ∃ A B, Valid A ∧ Valid B ∧ freeCell D c h A B =
      -D * threshold D h + k * (threshold D h-r^2) - (entropy r+entropy t)/c := by
  let p := √(r^2-axisA D h k ^ 2)
  let X : Spin := (axisA D h k,p)
  let Y : Spin := (axisB D h k,k*p)
  have x : len X = r := by
    have f : X.1 ^ 2 + X.2 ^ 2 = r^2 := by
      change axisA D h k ^ 2 + p ^ 2 = _
      rw [show p ^ 2 = _ from sq_sqrt (sub_pos.mpr hp).le]
      ring
    rw [len,f,sqrt_sq hr.1.le]
  have y : len Y = t := by
    have f := tilt_radii (A:=X) (B:=Y) (h:=h) hD hk rfl rfl rfl
    rw [x,← e] at f
    nlinarith [len_nonneg Y,ht.1]
  refine ⟨X,Y,⟨sqrt_nonneg _,?_⟩,⟨mul_nonneg hk.le (sqrt_nonneg _),?_⟩,?_⟩
  · rw [← len_sq,x]
    nlinarith [hr.1,hr.2]
  · rw [← len_sq,y]
    nlinarith [ht.1,ht.2]
  rw [tilt_value (A:=X) (B:=Y) (h:=h) hD hk rfl rfl rfl c,x,y]

def fit (Z r t : ℝ) := √((Z-t^2)/(Z-r^2))

theorem fit_eq {Z : ℝ} (hr : r^2 < Z) (e : Z-t^2 = k^2*(Z-r^2)) (hk : 0 < k) :
    fit Z r t = k := by
  rw [fit, e,mul_div_cancel_right₀ _ (sub_pos.mpr hr).ne',sqrt_sq hk.le]

theorem fit_upper {Z : ℝ} (hr : r^2 < Z) (ht : t^2 < Z) (hs : 0 < s) :
    0 < fit Z r t ∧ Z - t^2 = fit Z r t ^ 2 * (Z-r^2) ∧
    fit Z r t * (Z-r^2) ≤ (s * (Z-r^2) + (Z-t^2)/s) / 2 := by
  have a := sub_pos.mpr hr
  have b := sub_pos.mpr ht
  have e : Z-t^2 = fit Z r t ^ 2 * (Z-r^2) := by
    rw [fit,sq_sqrt (div_pos b a).le,div_mul_cancel₀ _ a.ne']
  refine ⟨sqrt_pos_of_pos (div_pos b a),e,?_⟩
  rw [e]
  field_simp
  nlinarith [sq_nonneg (s - fit Z r t)]

end Cell
end HH
