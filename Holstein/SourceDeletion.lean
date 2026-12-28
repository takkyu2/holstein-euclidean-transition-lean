module

public import Holstein.ThinningDraw
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical
variable {w : Finset V → ℝ} {z : Finset V → ℂ} {K : ℝ}


def totalC (z : Finset V → ℂ) (A : Finset V) := ∑ C ∈ A.powerset, z C

def distributed (z : Finset V → ℂ) :=
  ∀ A B, G.apart A B → z (A ∪ B) = z A * z B

theorem piecesC (i : V) (A : Finset V) (f : Finset V → ℂ) :
    (∑ t ∈ G.choices A i, f (joined t)) = ∑ D ∈ A.powerset with i ∈ D, f D := by
  apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum]
  · exact G.sum_parts i A (fun B => (f B).re)
  exact G.sum_parts i A (fun B => (f B).im)

theorem stepC (h : G.distributed z) (A : Finset V) (i : V) :
    totalC z A = totalC z (A.erase i) +
      ∑ C ∈ G.clan i A, z C * totalC z (A \ G.halo C) := by
  have r := G.piecesC i A z
  have q : (A.powerset.filter fun t => i ∉ t) = (A.erase i).powerset := by
    ext z
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · exact fun e x k => mem_erase.mpr ⟨fun b => e.2 (b ▸ k),e.1 k⟩
    · exact fun e => ⟨fun _ k => (mem_erase.mp (e k)).2,fun j => (mem_erase.mp (e j)).1 rfl⟩
  unfold totalC
  rw [← sum_filter_add_sum_filter_not A.powerset (i ∈ ·) z,← r,q,add_comm]
  congr 1
  rw [choices,sum_sigma]
  refine sum_congr rfl fun C x => ?_
  rw [mul_sum]
  exact sum_congr rfl fun B b =>
    h C B (G.selected (t:=⟨C,B⟩) (mem_sigma.mpr ⟨x,b⟩)).2.1

end Gas.Net
end HH
