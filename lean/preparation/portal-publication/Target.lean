import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ lam : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ,
    ((∀ i, (lam i).IsHermitian) ∧ (∀ i, (lam i).trace = 0) ∧
      (∀ i j, (lam i * lam j).trace = if i = j then 2 else 0)) →
    ∃ Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      let A : Matrix (Fin (d ^ 2 - 1)) (Fin (d ^ 2 - 1)) ℝ :=
        fun i j => (1 / 2 : ℝ) * (lam i * Φ (lam j)).trace.re
      let c : Fin (d ^ 2 - 1) → ℝ :=
        fun i => (lam i * Φ ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))).trace.re
      let nuclearNorm : ℝ :=
        open MatrixOrder in
        RCLike.re (CFC.sqrt (Aᴴ * A)).trace
      (∃ (k : ℕ) (E σ : Fin k → Matrix (Fin d) (Fin d) ℂ),
        (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1 ∧
          (∀ a, (σ a).PosSemidef ∧ (σ a).trace = 1) ∧
          (∀ X, Φ X = ∑ a, (E a * X).trace • σ a)) ∧
        c ≠ 0 ∧
          nuclearNorm ^ 2 + ((d : ℝ) * ((d : ℝ) - 1) / 2) * (∑ i, c i ^ 2) =
            ((d : ℝ) - 1) ^ 2
