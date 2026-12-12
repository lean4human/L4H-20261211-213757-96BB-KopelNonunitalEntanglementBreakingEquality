import Target

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

private def Kopel.frame {d : ℕ} (lam : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) :
    Option (Fin (d ^ 2 - 1)) → Matrix (Fin d) (Fin d) ℂ
  | none => 1
  | some i => lam i

private def Kopel.weight (d : ℕ) : Option (Fin (d ^ 2 - 1)) → ℂ
  | none => d
  | some _ => 2

private theorem Kopel.trace_frame {d : ℕ}
    {lam : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ}
    (htrace : ∀ i, (lam i).trace = 0)
    (hpair : ∀ i j, (lam i * lam j).trace = if i = j then 2 else 0)
    (i j : Option (Fin (d ^ 2 - 1))) :
    (Kopel.frame lam i * Kopel.frame lam j).trace =
      if i = j then Kopel.weight d i else 0 := by
  cases i <;> cases j <;>
    simp [Kopel.frame, Kopel.weight, htrace, hpair, Fintype.card_fin]

private theorem Kopel.trace_combination {d : ℕ}
    {lam : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ}
    (htrace : ∀ i, (lam i).trace = 0)
    (hpair : ∀ i j, (lam i * lam j).trace = if i = j then 2 else 0)
    (g : Option (Fin (d ^ 2 - 1)) → ℂ) (i : Option (Fin (d ^ 2 - 1))) :
    (Kopel.frame lam i * (∑ j, g j • Kopel.frame lam j)).trace =
      g i * Kopel.weight d i := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, Kopel.trace_frame htrace hpair, smul_eq_mul,
    mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]

private theorem Kopel.trace_expansion {d : ℕ} (hd : 3 ≤ d)
    {lam : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ}
    (htrace : ∀ i, (lam i).trace = 0)
    (hpair : ∀ i j, (lam i * lam j).trace = if i = j then 2 else 0)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (X.trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      (∑ i, ((lam i * X).trace / 2) • lam i) = X := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hw : ∀ i, Kopel.weight d i ≠ 0 := by
    intro i
    cases i <;> simp [Kopel.weight, hd0]
  have hind : LinearIndependent ℂ (Kopel.frame lam) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := Kopel.trace_combination htrace hpair g i
    rw [hg, mul_zero, trace_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hw i)
  have hcard : Fintype.card (Option (Fin (d ^ 2 - 1))) =
      Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel hd1, Module.finrank_matrix]
    simp [pow_two]
  let basis := basisOfLinearIndependentOfCardEqFinrank' (Kopel.frame lam) hind hcard
  have hb : ⇑basis = Kopel.frame lam := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hsum : ∑ i, basis.repr X i • Kopel.frame lam i = X := by
    simpa only [hb] using basis.sum_repr X
  have hrepr (i : Option (Fin (d ^ 2 - 1))) :
      basis.repr X i = (Kopel.frame lam i * X).trace / Kopel.weight d i := by
    apply (eq_div_iff (hw i)).2
    rw [← Kopel.trace_combination htrace hpair (fun j => basis.repr X j) i, hsum]
  simpa only [hrepr, Fintype.sum_option, Kopel.frame, Kopel.weight, one_mul] using hsum

private theorem Kopel.trace_projector {d : ℕ} (a : Fin d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (X * Matrix.single a a 1).trace = X a a := by
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

private theorem Kopel.sum_diagonal_sq {d : ℕ} (hd : 3 ≤ d) (a : Fin d)
    {lam : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ}
    (hherm : ∀ i, (lam i).IsHermitian)
    (htrace : ∀ i, (lam i).trace = 0)
    (hpair : ∀ i j, (lam i * lam j).trace = if i = j then 2 else 0) :
    (∑ i, (lam i a a).re ^ 2) = 2 * ((d : ℝ) - 1) / d := by
  let P : Matrix (Fin d) (Fin d) ℂ := Matrix.single a a 1
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a a)
    (Kopel.trace_expansion hd htrace hpair P)
  have hentry : (1 / (d : ℂ)) + ∑ i, (lam i a a / 2) * lam i a a = 1 := by
    simpa [P, Matrix.trace_single_eq_same, Kopel.trace_projector, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply] using h
  have hreal (i : Fin (d ^ 2 - 1)) : (lam i a a).im = 0 :=
    Complex.conj_eq_iff_im.mp ((hherm i).apply a a)
  have hterm (i : Fin (d ^ 2 - 1)) :
      ((lam i a a / 2) * lam i a a).re = (lam i a a).re ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, Complex.div_ofNat_re, Complex.mul_re, hreal]
    ring
  have hre := congrArg Complex.re hentry
  simp only [Complex.add_re, Complex.re_sum, hterm, Complex.one_re] at hre
  rw [← Finset.sum_div] at hre
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hr : ((1 / (d : ℂ)).re) = 1 / (d : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hr] at hre
  field_simp at hre ⊢
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd lam ⟨hherm, htrace, hpair⟩
  let a : Fin d := ⟨0, by omega⟩
  let P : Matrix (Fin d) (Fin d) ℂ := Matrix.single a a 1
  let Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.id.smulRight P).comp (Matrix.traceLinearMap (Fin d) ℂ ℂ)
  have hΦ (X : Matrix (Fin d) (Fin d) ℂ) : Φ X = X.trace • P := rfl
  have hP : P.trace = 1 := trace_single_eq_same a 1
  have hpos : P.PosSemidef := by
    change (Matrix.single a a (1 : ℂ)).PosSemidef
    rw [← Matrix.diagonal_single]
    apply PosSemidef.diagonal
    intro i
    by_cases hi : a = i <;> simp [hi]
  refine ⟨Φ, ?_⟩
  dsimp only
  refine ⟨⟨1, fun _ => 1, fun _ => P, fun _ => PosSemidef.one, by simp,
    fun _ => ⟨hpos, hP⟩, fun X => by simp [hΦ]⟩, ?_⟩
  have hA : (fun i j => (1 / 2 : ℝ) * (lam i * Φ (lam j)).trace.re) =
      (0 : Matrix (Fin (d ^ 2 - 1)) (Fin (d ^ 2 - 1)) ℝ) := by
    ext i j
    simp [hΦ, htrace]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hΦone : Φ ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) = P := by
    rw [hΦ, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      one_div, inv_mul_cancel₀ hd0, one_smul]
  have hc (i : Fin (d ^ 2 - 1)) :
      (lam i * Φ ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))).trace.re =
        (lam i a a).re := by
    rw [hΦone, show (lam i * P).trace = lam i a a from Kopel.trace_projector a _]
  have hsum := Kopel.sum_diagonal_sq hd a hherm htrace hpair
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsumpos : (0 : ℝ) < 2 * ((d : ℝ) - 1) / d := by
    apply div_pos <;> linarith
  refine ⟨?_, ?_⟩
  · simp_rw [hc]
    intro hz
    have hzero (i : Fin (d ^ 2 - 1)) : (lam i a a).re = 0 := congrFun hz i
    simp [hzero] at hsum
    linarith
  · simp_rw [hc]
    rw [hsum, hA]
    simp [CFC.sqrt_zero]
    field_simp
