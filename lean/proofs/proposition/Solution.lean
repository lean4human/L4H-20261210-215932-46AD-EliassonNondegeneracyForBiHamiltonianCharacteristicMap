import Target

private abbrev I46 := Fin 1 ⊕ Fin 1
private abbrev E46 := I46 → ℝ

private abbrev J46 : Matrix I46 I46 ℝ := fun i j =>
  match i, j with
  | Sum.inl a, Sum.inr b => if a = b then 1 else 0
  | Sum.inr a, Sum.inl b => if a = b then -1 else 0
  | _, _ => 0

private def f46 (x : E46) : ℝ :=
  1 + (x (Sum.inl 0)) ^ 2 + (x (Sum.inr 0)) ^ 2

private lemma f46_pos (x : E46) : 0 < f46 x := by
  unfold f46
  positivity

private lemma f46_ne_zero (x : E46) : f46 x ≠ 0 := (f46_pos x).ne'

private lemma contDiff_f46 : ContDiff ℝ ⊤ f46 := by
  unfold f46
  have h1 : ContDiff ℝ ⊤ (fun x : E46 => x (Sum.inl 0)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inl 0 : I46)).contDiff
  have h2 : ContDiff ℝ ⊤ (fun x : E46 => x (Sum.inr 0)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inr 0 : I46)).contDiff
  exact (contDiff_const.add (h1.pow 2)).add (h2.pow 2)

private lemma hasFDerivAt_f46 (x : E46) :
    HasFDerivAt f46
      ((2 * x (Sum.inl 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : I46) +
        (2 * x (Sum.inr 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0 : I46)) x := by
  unfold f46
  have h1 : HasFDerivAt (fun y : E46 => y (Sum.inl 0))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inl 0 : I46)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inl 0 : I46)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E46 => y (Sum.inr 0))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inr 0 : I46)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inr 0 : I46)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : E46 => (y (Sum.inl 0)) ^ 2)
      ((2 * x (Sum.inl 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : I46)) x := by
    have h := h1.pow 2
    simpa [pow_one, smul_smul, mul_comm] using h
  have hp2 : HasFDerivAt (fun y : E46 => (y (Sum.inr 0)) ^ 2)
      ((2 * x (Sum.inr 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0 : I46)) x := by
    have h := h2.pow 2
    simpa [pow_one, smul_smul, mul_comm] using h
  convert ((hasFDerivAt_const (1 : ℝ) x).add hp1).add hp2 using 1
  simp

private def phi46 (x : E46) : Fin 1 → ℝ := fun _ => f46 x

private def dphi46CLM (x : E46) : E46 →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ =>
    (2 * x (Sum.inl 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : I46) +
      (2 * x (Sum.inr 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0 : I46)

private lemma hasFDerivAt_phi46 (x : E46) : HasFDerivAt phi46 (dphi46CLM x) x := by
  exact hasFDerivAt_pi.mpr fun _ => hasFDerivAt_f46 x

private lemma fderiv_phi46 (x : E46) : fderiv ℝ phi46 x = dphi46CLM x :=
  (hasFDerivAt_phi46 x).fderiv

private lemma jacobi_scalar_J46 (g : E46 → ℝ) (x : E46) (e : I46 → E46) :
    ∀ i j k : I46,
      (Finset.univ.sum fun l : I46 =>
        (g x • J46) i l *
          fderiv ℝ (fun y => (g y • J46) j k) x (e l) +
        (g x • J46) j l *
          fderiv ℝ (fun y => (g y • J46) k i) x (e l) +
        (g x • J46) k l *
          fderiv ℝ (fun y => (g y • J46) i j) x (e l)) = 0 := by
  intro i j k
  have hneg : ∀ v : E46, fderiv ℝ (fun y => -(g y)) x v = -(fderiv ℝ g x v) := fun v => by
    have : (fun y => -(g y)) = -g := rfl
    rw [this, fderiv_neg, ContinuousLinearMap.neg_apply]
  have hzero : ∀ v : E46, fderiv ℝ (fun _ : E46 => (0 : ℝ)) x v = 0 := fun v => by
    simp
  rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases k with ⟨k, hk⟩ | ⟨k, hk⟩
  all_goals
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hi0; subst hj0; subst hk0
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, J46,
      ↓reduceIte, mul_one, mul_zero, mul_neg, hneg, hzero]
    ring

private lemma jacobi_of_eq_scalar_J46 (Q : E46 → Matrix I46 I46 ℝ) (g : E46 → ℝ)
    (hQ : ∀ y, Q y = g y • J46) (x : E46) (e : I46 → E46) :
    ∀ i j k : I46,
      (Finset.univ.sum fun l : I46 =>
        Q x i l * fderiv ℝ (fun y => Q y j k) x (e l) +
        Q x j l * fderiv ℝ (fun y => Q y k i) x (e l) +
        Q x k l * fderiv ℝ (fun y => Q y i j) x (e l)) = 0 := by
  have hQf : Q = fun y => g y • J46 := funext hQ
  subst hQf
  exact jacobi_scalar_J46 g x e

private abbrev K46 := Fin 1 ⊕ (Fin 0 ⊕ (Fin 0 ⊕ Fin 0))
private abbrev R46 := (K46 ⊕ K46) → ℝ

private def T46 : R46 →ₗ[ℝ] E46 where
  toFun u i := match i with
    | Sum.inl _ => u (Sum.inl (Sum.inl 0))
    | Sum.inr _ => u (Sum.inr (Sum.inl 0))
  map_add' u v := by
    ext i; rcases i with _ | _ <;> rfl
  map_smul' r u := by
    ext i; rcases i with _ | _ <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨1, Set.univ, (fun x => f46 x • J46), (fun x => (-(f46 x)⁻¹) • J46), phi46, ?_⟩
  refine ⟨by norm_num, isOpen_univ, Set.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContDiffOn for W and B
    intro i j
    constructor
    · have h : ContDiff ℝ ⊤ (fun x : E46 => (f46 x • J46) i j) :=
        contDiff_f46.mul contDiff_const
      exact h.contDiffOn
    · have h : ContDiff ℝ ⊤ (fun x : E46 => ((-(f46 x)⁻¹) • J46) i j) :=
        (contDiff_f46.inv f46_ne_zero).neg.mul contDiff_const
      exact h.contDiffOn
  · -- ContDiffOn for phi
    exact (contDiff_pi.mpr fun _ => contDiff_f46).contDiffOn
  · -- ∃ x ∈ U, W x ≠ J
    refine ⟨fun i => if i = Sum.inl 0 then 1 else 0, Set.mem_univ _, ?_⟩
    intro h
    have h01 := congrArg (fun M : Matrix I46 I46 ℝ => M (Sum.inl 0) (Sum.inr 0)) h
    simp [f46, J46] at h01
  · -- W skew-symmetric and W * B = 1, B * W = 1
    intro x _
    have hne := f46_ne_zero x
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
        (have : i = 0 := by omega) <;> (have : j = 0 := by omega) <;> subst_vars <;>
        simp [J46]
    · ext i j
      rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
        (have : i = 0 := by omega) <;> (have : j = 0 := by omega) <;> subst_vars <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, J46, Matrix.one_apply] <;>
        field_simp [hne]
    · ext i j
      rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
        (have : i = 0 := by omega) <;> (have : j = 0 := by omega) <;> subst_vars <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, J46, Matrix.one_apply] <;>
        field_simp [hne]
  · -- Jacobi identity for pencil a • (-J) + b • B y
    intro a b x _
    intro i j k
    dsimp only
    have h := jacobi_scalar_J46 (fun y => -a - b * (f46 y)⁻¹) x
      (fun l m => @ite ℝ (m = l) (Classical.propDecidable _) 1 0) i j k
    refine (Finset.sum_congr rfl fun l _ => ?_).trans h
    have haux : ∀ (M : Matrix I46 I46 ℝ) (_ : M = J46) (p q : I46) (y : E46),
        (a • (-M) + b • ((-(f46 y)⁻¹) • J46)) p q =
        ((-a - b * (f46 y)⁻¹) • J46) p q := by
      intro M hM p q y
      rw [hM]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    have hfd : ∀ (M : Matrix I46 I46 ℝ) (hM : M = J46) (p q : I46),
        fderiv ℝ (fun y : E46 => (a • (-M) + b • ((-(f46 y)⁻¹) • J46)) p q) x =
        fderiv ℝ (fun y : E46 => ((-a - b * (f46 y)⁻¹) • J46) p q) x := fun M hM p q =>
      congrArg (fun F => fderiv ℝ F x) (funext fun y => haux M hM p q y)
    have hJ : ∀ (M : Matrix I46 I46 ℝ),
        (∀ p q : I46, M p q = J46 p q) → M = J46 := fun M hM => Matrix.ext hM
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine congrArg₂ (· * ·) (haux _ ?_ i l x) (congrArg₂ (fun (L : E46 →L[ℝ] ℝ) (v : E46) => L v) (hfd _ ?_ j k) (funext fun m => by by_cases hm : m = l <;> simp [hm])) <;>
        (ext p q; rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          (have : p = 0 := by omega) <;> (have : q = 0 := by omega) <;> subst_vars <;> simp [J46])
    · refine congrArg₂ (· * ·) (haux _ ?_ j l x) (congrArg₂ (fun (L : E46 →L[ℝ] ℝ) (v : E46) => L v) (hfd _ ?_ k i) (funext fun m => by by_cases hm : m = l <;> simp [hm])) <;>
        (ext p q; rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          (have : p = 0 := by omega) <;> (have : q = 0 := by omega) <;> subst_vars <;> simp [J46])
    · refine congrArg₂ (· * ·) (haux _ ?_ k l x) (congrArg₂ (fun (L : E46 →L[ℝ] ℝ) (v : E46) => L v) (hfd _ ?_ i j) (funext fun m => by by_cases hm : m = l <;> simp [hm])) <;>
        (ext p q; rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          (have : p = 0 := by omega) <;> (have : q = 0 := by omega) <;> subst_vars <;> simp [J46])
  · -- Charpoly of (-J) * W x
    intro x _
    have hmat : (-J46) * (f46 x • J46) = Matrix.diagonal (fun _ : I46 => f46 x) := by
      ext i j
      rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
        (have : i = 0 := by omega) <;> (have : j = 0 := by omega) <;> subst_vars <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, J46, Matrix.diagonal_apply]
    change ((-J46) * (f46 x • J46)).charpoly = _
    rw [hmat, Matrix.charpoly, Matrix.charmatrix]
    have hdiag : Matrix.scalar I46 Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal fun _ : I46 => f46 x) =
        Matrix.diagonal (fun _ : I46 => Polynomial.X - Polynomial.C (f46 x)) := by
      ext i j
      rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
        (have : i = 0 := by omega) <;> (have : j = 0 := by omega) <;> subst_vars <;>
        simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hdiag, Matrix.det_diagonal]
    simp [Fintype.prod_sum_type, Fin.prod_univ_one, sq, phi46]
  · -- Poisson commutativity of phi
    intro x _ i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    change (Finset.univ.sum fun a : I46 => Finset.univ.sum fun b : I46 =>
      fderiv ℝ (fun y => phi46 y 0) x (fun j => if j = a then 1 else 0) * (-J46) a b *
        fderiv ℝ (fun y => phi46 y 0) x (fun j => if j = b then 1 else 0)) = 0
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.neg_apply, J46, ↓reduceIte,
      neg_zero, mul_zero, zero_mul, add_zero, zero_add]
    ring
  · -- Critical set has measure zero
    have hsub : {x : E46 | x ∈ (Set.univ : Set E46) ∧ ¬ Function.Surjective (fderiv ℝ phi46 x)} ⊆
        {(0 : E46)} := by
      intro x hx
      rw [Set.mem_singleton_iff]
      by_contra hx0
      apply hx.2
      rw [fderiv_phi46]
      intro y
      by_cases h1 : x (Sum.inl 0) ≠ 0
      · refine ⟨fun i => if i = Sum.inl 0 then y 0 / (2 * x (Sum.inl 0)) else 0, ?_⟩
        ext k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        simp only [dphi46CLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          ↓reduceIte, Sum.inr_ne_inl, mul_zero, add_zero]
        field_simp [h1]
      · push_neg at h1
        have h2 : x (Sum.inr 0) ≠ 0 := by
          intro h2
          apply hx0
          ext i
          rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> (have : i = 0 := by omega) <;> subst_vars
          · exact h1
          · exact h2
        refine ⟨fun i => if i = Sum.inr 0 then y 0 / (2 * x (Sum.inr 0)) else 0, ?_⟩
        ext k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        simp only [dphi46CLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          ↓reduceIte, Sum.inl_ne_inr, mul_zero, zero_add]
        field_simp [h2]
    exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton (0 : E46))
  · -- Williamson / Eliasson nondegeneracy at 0
    refine ⟨1, 0, 0, ?_⟩
    have hdphi0 : fderiv ℝ phi46 (0 : E46) = 0 := by
      rw [fderiv_phi46]
      ext v k
      simp [dphi46CLM]
    refine ⟨by norm_num, ?_, T46, (fun _ _ => (1 / 2 : ℝ)), ?_, ?_, ?_, ?_, ?_⟩
    · -- finrank (range dphi) + 1 = 1
      rw [hdphi0]
      simp
    · -- ∀ u, dphi (T u) = 0
      intro u
      rw [hdphi0]
      simp
    · -- symplForm (T u) (T v) = redOmega u v
      intro u v
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, J46, T46,
        LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_zero, zero_mul, mul_one, mul_neg,
        zero_add]
      ring
    · -- Surjectivity of T onto ker dphi
      intro v _
      let u0 : R46 := fun s => match s with
        | Sum.inl _ => v (Sum.inl 0)
        | Sum.inr _ => v (Sum.inr 0)
      refine ⟨u0, ?_⟩
      intro w _
      have hzero : v - T46 u0 = 0 := by
        ext i
        rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> (have : i = 0 := by omega) <;> subst_vars <;>
          simp [T46, u0]
      rw [hzero]
      simp
    · -- fderiv (combination (c i)) 0 = 0
      intro i
      have hcomb : (fun x : E46 => Finset.univ.sum fun j : Fin 1 => (1 / 2 : ℝ) * phi46 x j) =
          (fun x : E46 => (1 / 2 : ℝ) * f46 x) := by
        funext x; simp [phi46]
      dsimp only
      rw [hcomb]
      have hfd : HasFDerivAt (fun x : E46 => (1 / 2 : ℝ) * f46 x)
          ((1 / 2 : ℝ) • ((2 * (0 : E46) (Sum.inl 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : I46) +
            (2 * (0 : E46) (Sum.inr 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0 : I46))) 0 :=
        (hasFDerivAt_f46 0).const_mul (1 / 2 : ℝ)
      rw [hfd.fderiv]
      ext v
      simp
    · -- Hessian = williamsonHessian
      intro i u v
      have hcomb : (fun x : E46 => Finset.univ.sum fun j : Fin 1 => (1 / 2 : ℝ) * phi46 x j) =
          (fun x : E46 => (1 / 2 : ℝ) * f46 x) := by
        funext x; simp [phi46]
      simp_rw [hcomb]
      have hfd1 : ∀ x : E46,
          fderiv ℝ (fun y : E46 => (1 / 2 : ℝ) * f46 y) x (T46 u) =
            x (Sum.inl 0) * (T46 u) (Sum.inl 0) + x (Sum.inr 0) * (T46 u) (Sum.inr 0) := by
        intro x
        have h := ((hasFDerivAt_f46 x).const_mul (1 / 2 : ℝ)).fderiv
        rw [h]
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
      simp_rw [hfd1]
      have hfd2 : HasFDerivAt
          (fun x : E46 => x (Sum.inl 0) * (T46 u) (Sum.inl 0) + x (Sum.inr 0) * (T46 u) (Sum.inr 0))
          (((T46 u) (Sum.inl 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : I46) +
            ((T46 u) (Sum.inr 0)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0 : I46)) 0 := by
        have h1 : HasFDerivAt (fun x : E46 => x (Sum.inl 0) * (T46 u) (Sum.inl 0))
            (((T46 u) (Sum.inl 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inl 0 : I46)) 0 := by
          have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inl 0 : I46)).hasFDerivAt (x := (0 : E46))).const_mul ((T46 u) (Sum.inl 0))
          convert h using 1
          funext y; simp [mul_comm]
        have h2 : HasFDerivAt (fun x : E46 => x (Sum.inr 0) * (T46 u) (Sum.inr 0))
            (((T46 u) (Sum.inr 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inr 0 : I46)) 0 := by
          have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I46 => ℝ) (Sum.inr 0 : I46)).hasFDerivAt (x := (0 : E46))).const_mul ((T46 u) (Sum.inr 0))
          convert h using 1
          funext y; simp [mul_comm]
        exact h1.add h2
      rw [hfd2.fderiv]
      rcases i with i | (i | (i | i))
      · have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, T46, LinearMap.coe_mk, AddHom.coe_mk]
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 i
