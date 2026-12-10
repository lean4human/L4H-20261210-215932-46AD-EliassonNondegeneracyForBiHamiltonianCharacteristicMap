import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∃ n : ℕ,
      let I := Fin n ⊕ Fin n
      let E := I → ℝ
      let J : Matrix I I ℝ := fun i j =>
        match i, j with
        | Sum.inl a, Sum.inr b => if a = b then 1 else 0
        | Sum.inr a, Sum.inl b => if a = b then -1 else 0
        | _, _ => 0
      let symplForm : E → E → ℝ := fun v w =>
        Finset.univ.sum fun i => Finset.univ.sum fun j => v i * J i j * w j
      let coordDeriv : (E → ℝ) → E → I → ℝ := fun f x i =>
        fderiv ℝ f x (fun j => if j = i then 1 else 0)
      let jacobi : (E → Matrix I I ℝ) → E → Prop := fun Q x =>
        ∀ i j k : I,
          (Finset.univ.sum fun l =>
            Q x i l * coordDeriv (fun y => Q y j k) x l +
            Q x j l * coordDeriv (fun y => Q y k i) x l +
            Q x k l * coordDeriv (fun y => Q y i j) x l) = 0
      ∃ (U : Set E) (W B : E → Matrix I I ℝ) (phi : E → Fin n → ℝ),
        let dphi := fderiv ℝ phi (0 : E)
        0 < n ∧ IsOpen U ∧ (0 : E) ∈ U ∧
        (∀ i j : I,
          ContDiffOn ℝ ⊤ (fun x => W x i j) U ∧
          ContDiffOn ℝ ⊤ (fun x => B x i j) U) ∧
        ContDiffOn ℝ ⊤ phi U ∧
        (∃ x ∈ U, W x ≠ J) ∧
        (∀ x ∈ U, (W x).transpose = -W x ∧ W x * B x = 1 ∧ B x * W x = 1) ∧
        (∀ (a b : ℝ) (x : E), x ∈ U → jacobi (fun y => a • (-J) + b • B y) x) ∧
        (∀ x ∈ U,
          Matrix.charpoly ((-J) * W x) =
            (Polynomial.X ^ n -
              Finset.univ.sum (fun i : Fin n =>
                Polynomial.C (phi x i) * Polynomial.X ^ (n - (i.val + 1)))) ^ 2) ∧
        (∀ x ∈ U, ∀ i j : Fin n,
          (Finset.univ.sum fun a => Finset.univ.sum fun b =>
            coordDeriv (fun y => phi y i) x a * (-J) a b *
              coordDeriv (fun y => phi y j) x b) = 0) ∧
        (MeasureTheory.volume : MeasureTheory.Measure E)
          {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ phi x)} = 0 ∧
        ∃ ke kh kf : ℕ,
          let m := ke + kh + 2 * kf
          let K := Fin ke ⊕ (Fin kh ⊕ (Fin kf ⊕ Fin kf))
          let R := (K ⊕ K) → ℝ
          let q : R → K → ℝ := fun u i => u (Sum.inl i)
          let p : R → K → ℝ := fun u i => u (Sum.inr i)
          let redOmega : R → R → ℝ := fun u v =>
            Finset.univ.sum fun i : K => q u i * p v i - p u i * q v i
          let cross : R → R → K → K → ℝ := fun u v i j =>
            q u i * p v j + q v i * p u j
          let williamsonHessian : K → R → R → ℝ := fun i u v =>
            match i with
            | Sum.inl _ => q u i * q v i + p u i * p v i
            | Sum.inr (Sum.inl _) => cross u v i i
            | Sum.inr (Sum.inr (Sum.inl j)) =>
                let i' : K := Sum.inr (Sum.inr (Sum.inr j))
                cross u v i i + cross u v i' i'
            | Sum.inr (Sum.inr (Sum.inr j)) =>
                let i' : K := Sum.inr (Sum.inr (Sum.inl j))
                cross u v i' i - cross u v i i'
          let combination : (Fin n → ℝ) → E → ℝ := fun c x =>
            Finset.univ.sum fun j : Fin n => c j * phi x j
          0 < m ∧ Module.finrank ℝ (LinearMap.range dphi.toLinearMap) + m = n ∧
          ∃ (T : R →ₗ[ℝ] E) (c : K → Fin n → ℝ),
            (∀ u, dphi (T u) = 0) ∧
            (∀ u v, symplForm (T u) (T v) = redOmega u v) ∧
            (∀ v : E, dphi v = 0 →
              ∃ u : R, ∀ w : E, dphi w = 0 → symplForm (v - T u) w = 0) ∧
            (∀ i : K, fderiv ℝ (combination (c i)) (0 : E) = 0) ∧
            (∀ (i : K) (u v : R),
              fderiv ℝ (fun x : E => fderiv ℝ (combination (c i)) x (T u)) (0 : E)
                (T v) = williamsonHessian i u v)
