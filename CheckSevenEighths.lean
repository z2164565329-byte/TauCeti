import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals

open Real

example (h : RiemannHypothesis) {x : ℝ} (hx : 4 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p : ℝ) ≤ x + 7 / 8 * √x * log x :=
  TauCeti.exists_prime_seven_eighths h hx

example (h : RiemannHypothesis) (n : ℕ) (hp : 3 < Nat.nth Nat.Prime n) :
    let p : ℝ := Nat.nth Nat.Prime n
    (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ 7 / 8 * √p * log p :=
  TauCeti.primeGap_seven_eighths h n hp

example (h : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x - 7 / 8 * √x * log x < p ∧ (p : ℝ) ≤ x :=
  TauCeti.exists_prime_seven_eighths_left h hx

#print axioms TauCeti.exists_prime_seven_eighths
#print axioms TauCeti.primeGap_seven_eighths
#print axioms TauCeti.carneiro_milinovich_soundararajan
#print axioms TauCeti.carneiro_milinovich_soundararajan_gap
#print axioms TauCeti.exists_prime_seven_eighths_left
