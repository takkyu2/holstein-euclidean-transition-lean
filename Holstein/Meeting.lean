module

public import Holstein.SelectField

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def zc (x y : ℝ) := (x+y)/2
def wc (x y : ℝ) := (x-y)/2
def jump (x y : ℝ) (s : Cell.Spin) := 2*(s.1-zc x y)
def exchangeCost (c x y : ℝ) (s : Cell.Spin) :=
  Cell.edgeC Δ c (zc x y) (wc x y) - Cell.edgeS Δ c s.1 s.2

def Ratio (d : ℕ) (c x y : ℝ) (s : Cell.Spin) := exp (d * exchangeCost c x y s)

structure Meeting (c H x y : ℝ) (s : Cell.Spin) : Prop where
  cpos : 0 < c
  field : H ∈ Set.Ioo 0 (Δ-1/32)
  shift : H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c)
  gap : 3/4 ≤ wc x y
  zc_bound : zc x y ∈ Set.Icc (0:ℝ) (1/2048)
  q_bound : jump x y s ∈ Set.Icc (8/5:ℝ) (9/5)
  r_bound : 1/3 < s.2
  edges : Cell.costs Δ c (zc x y) (wc x y) s.1 s.2
  colors : ∀ a b, Cell.Minimizes Δ c H a b ↔
    (a,b) = poleP x y ∨ (a,b) = poleM x y ∨ (a,b) = plane s
  below : ∀ k ∈ Set.Ico 0 H, ∀ a b, Cell.Minimizes Δ c k a b → super (a,b) = 0
  above : ∀ k ∈ Set.Ioc H (Δ-1/32), ∀ a b, Cell.Minimizes Δ c k a b → super (a,b) = 1

theorem meeting_exists (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s, Meeting c H x y s := by
  obtain ⟨R,H,p,_,_,g,w,e,_,_,_,z,d,b⟩ := Cell.unit_cell c hc
  have hh : H ∈ Set.Ioo 0 (Δ-1/32) :=
    ⟨by linarith [Cell.delta_mem.1,g.1],g.2⟩
  obtain ⟨a,j,_,_,r,h⟩ := e H (Set.Ioo_subset_Icc_self hh)
  refine ⟨H,(p H).1,(p H).2,Cell.latitude Δ H R,by
    refine ⟨by linarith,hh,w,?_,z,?_,r,b,?_,?_,?_⟩
    · unfold wc;linarith [a.1,j.2]
    · change 2 * (H/(exp 2+1)-((p H).1+(p H).2)/2) ∈ Set.Icc _ _
      constructor <;> linarith [d.1,d.2]
    · intro u v
      change Cell.Minimizes (exp 2) c H u v ↔ _
      simp only [h,le_refl,true_and,Cell.Axial,poleP,poleM,plane,Prod.mk.injEq,Δ,or_assoc]
    · intro k hk u v q
      obtain ⟨a₁,b₁,_,_,_,e₁⟩ := e k ⟨hk.1,hk.2.le.trans hh.2.le⟩
      have t := ((e₁ u v).mp q).resolve_right (fun f => hk.2.not_ge f.1)
      have o := endpoints (x:=(p k).1) (y:=(p k).2) (by linarith [a₁.1,b₁.2])
      rcases t.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact o.2.2.1
      exact o.2.2.2.2.2
    · intro k hk u v q
      obtain ⟨_,_,_,_,_,e₁⟩ := e k ⟨hh.1.le.trans hk.1.le,hk.2⟩
      obtain ⟨_,rfl,rfl⟩ := ((e₁ u v).mp q).resolve_left (fun f => hk.1.not_ge f.1)
      exact (plane_color _).2.2⟩

end Macro
end HH
