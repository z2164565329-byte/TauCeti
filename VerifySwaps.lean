import TauCeti.NumberTheory.Maynard.SwapCount

open TauCeti.SieveMaynard MaynardSwapCheck

-- Deleting the constant term works with either admissible addition.
example : Crosses (replaceOne (0, 0) (6, 4)) := by
  apply crosses_of_mem_winners
  decide +kernel

example : Crosses (replaceOne (0, 0) (4, 5)) := by
  apply crosses_of_mem_winners
  decide +kernel

-- Deleting (1,0) defeats even one of those two promising additions.
example : ¬ Crosses (replaceOne (1, 0) (6, 4)) := by
  rw [maynard_104_single_replacement_iff (by decide +kernel)]
  decide +kernel

#print axioms maynard_104_single_replacement_count
#print axioms maynard_104_single_replacement_iff
#print axioms crosses_of_mem_winners
#print axioms ratio_le_of_notMem_winners
#print axioms border_certificate
#print axioms crosses_validA
#print axioms crosses_validB
