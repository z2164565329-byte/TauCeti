import TauCeti.NumberTheory.Maynard.SharpDegree

open TauCeti.SieveMaynard MaynardSwapCheck

-- A single change fails through degree thirteen, then succeeds at fourteen.
example (d : ℕ) : Feasible d 1 ↔ 14 ≤ d := by
  rw [maynard_104_degree_replacements]
  omega

-- With a budget of two changes the breakpoint is twelve.
example (d : ℕ) : Feasible d 2 ↔ 12 ≤ d := by
  rw [maynard_104_degree_replacements]
  omega

-- At degree twelve any successful set must introduce two or more terms.
example (r : ℕ) : Feasible 12 r ↔ 2 ≤ r := by
  rw [maynard_104_degree_replacements]
  omega

#print axioms maynard_104_degree_replacements
#print axioms not_crosses_of_one_new
#print axioms replaceTwo_support
#print axioms replaceTwo_forms
#print axioms crosses_replaceTwo
#print axioms crosses_maynardSwap
