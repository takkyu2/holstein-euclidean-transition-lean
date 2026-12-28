module

public import Holstein.Crossing

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Twist

open Matrix Heat

section Product

variable {B U : Type} [Fintype B] [DecidableEq B] [Fintype U] [DecidableEq U]

def block (b : B) (A : Op U) : Op (B → U) :=
  embed (fun s => s b) (fun s a => Function.update s b a) A

theorem product_local (f : B → Vec U) (b : B) (A : Op U) :
    block b A *ᵥ pureVec f = pureVec (Function.update f b (A *ᵥ f b)) := by
  funext s
  rw [block,(place_law b).app,pure_at _ b s,Function.update_self]
  have h (v : B → Vec U) (i : U) :
      (∏ y ∈ univ.erase b, v y (Function.update s b i y)) =
      ∏ y ∈ univ.erase b, v y (s y) :=
    prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  have h' : (∏ y ∈ univ.erase b, Function.update f b (A *ᵥ f b) y (s y)) =
      ∏ y ∈ univ.erase b, f y (s y) :=
    prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  rw [h']
  simp only [mulVec,dotProduct,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [pure_at _ b,Function.update_self,h,mul_assoc]

theorem product_ev (f : B → Vec U) (h : ∀ b, mass (f b) = 1) (b : B) (A : Op U) :
    ev (pureVec f) (block b A) = ev (f b) A := by
  rw [ev,product_local,pure_dot,prod_eq_single b]
  · rw [Function.update_self];rfl
  · intro y _ hy
    rw [Function.update_of_ne hy,← mass_dot,h]
  · simp

def rowsM (V : Op U) : Op (B → U) := of fun i => pureVec (fun b => V (i b))

theorem rowsM_orth {V : Op U} (h : Ortho V) : Ortho (rowsM (B:=B) V) := by
  intro s t
  change pureVec (fun b => V (s b)) ⬝ᵥ pureVec (fun b => V (t b)) = _
  rw [pure_dot]
  trans ∏ i, if s i = t i then (1:ℝ) else 0
  · exact prod_congr rfl fun i _ => h (s i) (t i)
  by_cases e : s = t
  · simp [e]
  rw [ite_eq_right e]
  obtain ⟨b,q⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ b) (ite_eq_right q)

theorem mean_sum (f : B → Vec U) (h : ∀ b, mass (f b) = 1) (g : U → ℝ) :
    ev (pureVec f) (diagonal (fun s => ∑ b, g (s b))) = ∑ b, ev (f b) (diagonal g) := by
  rw [ev_diag]
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have a := product_ev f h b (diagonal g)
  rw [block,(place_law b).diag,ev_diag] at a
  exact a

end Product

variable {B X Y : Type} [Fintype B] [Fintype X] [Fintype Y] [DecidableEq B]
    {K : ℕ} (E : B × X ↪ Y)
variable [DecidableEq X] [DecidableEq Y]

def lift (u : Vec (Pile B X K)) : Vec (Basis Y K) :=
  spread (fill E) fun i => phase E i * u i

theorem lift_mass (u : Vec (Pile B X K)) : mass (lift E u) = mass u := by
  rw [lift,spread_mass (fill_inj E)]
  unfold mass
  refine sum_congr rfl fun s _ => ?_
  rw [mul_pow,sq (phase E s),phase_sq,one_mul]

theorem lift_ev (u : Vec (Pile B X K)) (A : Op (Pile B X K)) (H : Op (Basis Y K))
    (q : ∀ s t, phase E s * phase E t * H (fill E s) (fill E t) = A s t) :
    ev (lift E u) H = ev u A := by
  let M := of (fun s t => H (fill E s) (fill E t))
  rw [lift,spread_ev (A:=M) (fill_inj E) (by intros; rfl)]
  simp only [ev,dotProduct,mulVec,M,of_apply,Finset.mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [← q]
  ring

theorem local_jw (b : B) (e : Edge X) (s t : Pile B X K) :
    phase E s * phase E t *
      JW (edge E b e) (hop K) (fill E s) (fill E t) = block b (JW e (hop K)) s t := by
  simp only [JW,diagonal_mul,bond,block,embed,of_apply,view_eq,put_eq,(fill_inj E).eq_iff]
  by_cases r : Function.update s b (put e (s b) (view e (t b))) = t
  · have g := congrFun r b
    rw [Function.update_self] at g
    have g' : Function.update s b (t b) = t := by rwa [g] at r
    simp only [ite_eq_left g,ite_eq_left g',ite_eq_left r]
    by_cases n : hop K (view e (s b)) (view e (t b)) = 0
    · simp [n]
    rw [swap_sign E s t b e r n]
    have a : string (edge E b e) (fill E s) ^ 2 = 1 := by
      rw [← sq_abs,string_abs,one_pow]
    linear_combination string e (s b) * hop K (view e (s b)) (view e (t b)) * a
  · by_cases q : put e (s b) (view e (t b)) = t b
    · have g := r
      rw [q] at g
      simp [g,q]
    · simp [r,q]

end Twist
end HH
