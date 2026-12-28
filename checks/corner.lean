module

import Holstein.CornerTheorem

open HH HH.Z8

example (c : ℝ) (hc : 1000000 ≤ c) : LargeJump 3 c ∧ LargeJump 2 c :=
  ⟨large_jump 3 (by decide) (by decide) c hc,large_jump 2 (by decide) (by decide) c hc⟩

#check HH.Z8.large_jump
#print axioms HH.Z8.large_jump
#print axioms HH.Z8.thermodynamic_limit
#print axioms HH.Shard.periodic
#print axioms HH.Sew.universal
#print axioms HH.Lock.product
#print axioms HH.Replica.duet_close
#print axioms HH.Z8.maxwell
