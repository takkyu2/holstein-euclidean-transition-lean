module

public import Holstein.Compression

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {e : I → J}

variable {S : Type}

theorem pass (e : I → J) (M : S → COp I) (F : S → COp J) (q : List S) :
    (q.map (fun x => embedC e (M x) * F x)).prod * inclusion e =
      inclusion e * (q.map (fun x => M x * (F x).submatrix e e)).prod := by
  induction q with
  | nil => simp
  | cons x q ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [Matrix.mul_assoc,ih,← inc_compress e (F x),embedC]
    simp only [Matrix.mul_assoc]

theorem compress_trace (e : I → J) (M : S → COp I) (F : S → COp J)
    (q : List S) (h : q ≠ []) :
    trace (q.map (fun x => embedC e (M x) * F x)).prod =
      trace (q.map (fun x => M x * (F x).submatrix e e)).prod := by
  cases q with
  | nil => contradiction
  | cons x q =>
    simp only [List.map_cons,List.prod_cons]
    rw [embedC,← inc_compress e (F x)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [pass]

theorem restrict_trace (a : Function.Injective e) (M : S → Op I) (F : S → COp J)
    (q : List S) (h : q ≠ []) :
    trace (q.map (fun x => complexify (pad e (M x)) * F x)).prod =
      trace (q.map (fun x => complexify (M x) * (F x).submatrix e e)).prod := by
  simpa only [embedC_padding a] using compress_trace e (fun x => complexify (M x)) F q h

end Word
end HH
