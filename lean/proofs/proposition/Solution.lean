import Mathlib
import Target

open ComplexOrder

private def outer {n : Type} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => v i * star (v j)

private def ip {n : Type} [Fintype n] (u v : n → ℂ) : ℂ :=
  star u ⬝ᵥ v

private def vecNormSq {n : Type} [Fintype n] (v : n → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

private lemma ofReal_nonneg_c {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨hr, rfl⟩

private lemma psd_sum {n ι : Type} [Fintype n] (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _; simpa using Matrix.PosSemidef.zero
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma vecNormSq_nonneg {n : Type} [Fintype n] (v : n → ℂ) :
    0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma vecNormSq_eq_zero_iff {n : Type} [Fintype n] (v : n → ℂ) :
    vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have h0 : Complex.normSq (v i) = 0 := by
      have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (v j))
        (Finset.mem_univ i)
      have hge := Complex.normSq_nonneg (v i)
      dsimp [vecNormSq] at h
      linarith
    exact Complex.normSq_eq_zero.mp h0
  · rintro rfl
    simp [vecNormSq]

private lemma ip_self {n : Type} [Fintype n] (v : n → ℂ) :
    ip v v = (vecNormSq v : ℂ) := by
  simp only [ip, vecNormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma ip_conj_symm {n : Type} [Fintype n] (u v : n → ℂ) :
    star (ip u v) = ip v u := by
  simp only [ip, dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]

private lemma outer_isHermitian {n : Type} (v : n → ℂ) :
    (outer v).IsHermitian := by
  ext i j
  simp [outer, Matrix.conjTranspose_apply, mul_comm]

private lemma outer_mulVec {n : Type} [Fintype n] (v x : n → ℂ) :
    (outer v).mulVec x = ip v x • v := by
  funext i
  simp only [outer, ip, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma dotProduct_outer_mulVec {n : Type} [Fintype n] (v x : n → ℂ) :
    star x ⬝ᵥ (outer v).mulVec x = (Complex.normSq (ip v x) : ℂ) := by
  rw [outer_mulVec, dotProduct_smul, smul_eq_mul]
  have h : star x ⬝ᵥ v = star (ip v x) := by
    rw [ip_conj_symm]; rfl
  rw [h, Complex.star_def, Complex.mul_conj]

private lemma outer_posSemidef {n : Type} [Fintype n] (v : n → ℂ) :
    (outer v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨outer_isHermitian v, fun x => ?_⟩
  rw [dotProduct_outer_mulVec]
  exact ofReal_nonneg_c (Complex.normSq_nonneg _)

private lemma trace_outer {n : Type} [Fintype n] (v : n → ℂ) :
    (outer v).trace = (vecNormSq v : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, outer, Matrix.of_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

private lemma normSq_ip_le {n : Type} [Fintype n] (u v : n → ℂ) :
    Complex.normSq (ip u v) ≤ vecNormSq u * vecNormSq v := by
  have h1 : ‖ip u v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc ‖ip u v‖ = ‖∑ i, star (u i) * v i‖ := rfl
      _ ≤ ∑ i, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i, ‖u i‖ * ‖v i‖ := by simp
  have h2 : (∑ i, ‖u i‖ * ‖v i‖) ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h3 : Complex.normSq (ip u v) = ‖ip u v‖ ^ 2 := by
    rw [Complex.sq_norm]
  have hu : ∑ i, ‖u i‖ ^ 2 = vecNormSq u := by
    simp [vecNormSq, Complex.sq_norm]
  have hv : ∑ i, ‖v i‖ ^ 2 = vecNormSq v := by
    simp [vecNormSq, Complex.sq_norm]
  rw [h3, ← hu, ← hv]
  exact (sq_le_sq' (by linarith [norm_nonneg (ip u v), Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => mul_nonneg (norm_nonneg (u i)) (norm_nonneg (v i)))]) h1).trans h2

private lemma outer_le_vecNormSq_smul_one {n : Type} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    ((vecNormSq v : ℂ) • (1 : Matrix n n ℂ) - outer v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · have h1 : ((vecNormSq v : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
    exact h1.sub (outer_isHermitian v)
  · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_outer_mulVec]
    have hx : star x ⬝ᵥ x = (vecNormSq x : ℂ) := ip_self x
    rw [hx, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact ofReal_nonneg_c (sub_nonneg.mpr (normSq_ip_le v x))

private lemma psd_dotProduct_re_eq {n : Type} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (x : n → ℂ) :
    star x ⬝ᵥ A.mulVec x = ((star x ⬝ᵥ A.mulVec x).re : ℂ) := by
  have h0 : 0 ≤ star x ⬝ᵥ A.mulVec x := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
  have him : (star x ⬝ᵥ A.mulVec x).im = 0 := (Complex.le_def.mp h0).2.symm
  exact Complex.ext rfl (by simp [him])

private lemma psd_dotProduct_re_nonneg {n : Type} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ A.mulVec x).re := by
  have h0 : 0 ≤ star x ⬝ᵥ A.mulVec x := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
  exact (Complex.le_def.mp h0).1

private lemma spectral_outer_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ v : n → (n → ℂ), A = ∑ b, outer (v b) := by
  have hH : A.IsHermitian := hA.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary.val
  let ev : n → ℝ := hH.eigenvalues
  refine ⟨fun b i => (Real.sqrt (ev b) : ℂ) * U i b, ?_⟩
  have hspec := hH.spectral_theorem
  rw [hspec]
  ext i j
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, outer, Matrix.of_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [ite_true, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hev : 0 ≤ ev b := hA.eigenvalues_nonneg b
    have hsq : (Real.sqrt (ev b) : ℂ) * (Real.sqrt (ev b) : ℂ) = (ev b : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hev]
    have hstar : (star (U : Matrix n n ℂ)) b j = (starRingEnd ℂ) (U j b) := rfl
    rw [hstar, ← hsq]
    ring
  · intro x _ hxb; simp [hxb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma rankOne_pair_bound {n : Type} [Fintype n] (u v x : n → ℂ)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    Complex.normSq (ip u x) + Complex.normSq (ip v x) ≤
      (1 + ‖ip u v‖) * vecNormSq x := by
  set c : ℝ := ‖ip u v‖
  set α : ℂ := ip u x
  set β : ℂ := ip v x
  have hc : 0 ≤ c := norm_nonneg _
  have h1c : 0 < 1 + c := by linarith
  set lam : ℝ := (1 + c)⁻¹
  set w : n → ℂ := fun i => x i - (lam : ℂ) * (α * u i + β * v i)
  have hw0 : 0 ≤ vecNormSq w := vecNormSq_nonneg w
  have hexp : (vecNormSq w : ℂ) =
      (vecNormSq x : ℂ) -
        (lam : ℂ) * ((Complex.normSq α : ℂ) + (Complex.normSq β : ℂ)) -
        (lam : ℂ) * ((Complex.normSq α : ℂ) + (Complex.normSq β : ℂ)) +
        ((lam : ℂ) ^ 2) * (((Complex.normSq α : ℂ) + (Complex.normSq β : ℂ)) +
          (star α * β * ip u v + star β * α * ip v u)) := by
    rw [← ip_self w]
    have hlin : ip w w =
        ip x x - (lam : ℂ) * (α * ip x u + β * ip x v) -
        (lam : ℂ) * (star α * ip u x + star β * ip v x) +
        (lam : ℂ) ^ 2 * (star α * α * ip u u + star α * β * ip u v +
          star β * α * ip v u + star β * β * ip v v) := by
      have hrhs :
          ip x x - (lam : ℂ) * (α * ip x u + β * ip x v) -
          (lam : ℂ) * (star α * ip u x + star β * ip v x) +
          (lam : ℂ) ^ 2 * (star α * α * ip u u + star α * β * ip u v +
            star β * α * ip v u + star β * β * ip v v) =
          ∑ i : n, (star (x i) * x i -
            (lam : ℂ) * (α * (star (x i) * u i) + β * (star (x i) * v i)) -
            (lam : ℂ) * (star α * (star (u i) * x i) + star β * (star (v i) * x i)) +
            (lam : ℂ) ^ 2 * (star α * α * (star (u i) * u i) + star α * β * (star (u i) * v i) +
              star β * α * (star (v i) * u i) + star β * β * (star (v i) * v i))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hrhs]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, Pi.star_apply, star_sub, star_mul', star_add, Complex.star_def,
        Complex.conj_ofReal]
      ring
    rw [hlin, ip_self x, ip_self u, ip_self v, hu, hv, Complex.ofReal_one]
    have hxu : ip x u = star α := (ip_conj_symm u x).symm
    have hxv : ip x v = star β := (ip_conj_symm v x).symm
    rw [hxu, hxv]
    have hα1 : α * star α = (Complex.normSq α : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hα2 : star α * α = (Complex.normSq α : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hβ1 : β * star β = (Complex.normSq β : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hβ2 : star β * β = (Complex.normSq β : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hα1, hα2, hβ1, hβ2]
    ring
  have hexp_re : vecNormSq w =
      vecNormSq x - 2 * lam * (Complex.normSq α + Complex.normSq β) +
        lam ^ 2 * (Complex.normSq α + Complex.normSq β + 2 * (star α * β * ip u v).re) := by
    have hre := congrArg Complex.re hexp
    have hconj : star β * α * ip v u = star (star α * β * ip u v) := by
      simp only [star_mul', star_star, ip_conj_symm]; ring
    rw [hconj] at hre
    have hterm : star α * β * ip u v + star (star α * β * ip u v) =
        ((2 * (star α * β * ip u v).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp; ring
    rw [hterm] at hre
    have hcast : ((vecNormSq x : ℂ) -
        (lam : ℂ) * ((Complex.normSq α : ℂ) + (Complex.normSq β : ℂ)) -
        (lam : ℂ) * ((Complex.normSq α : ℂ) + (Complex.normSq β : ℂ)) +
        (lam : ℂ) ^ 2 * (((Complex.normSq α : ℂ) + (Complex.normSq β : ℂ)) +
          ((2 * (star α * β * ip u v).re : ℝ) : ℂ))) =
        ((vecNormSq x - 2 * lam * (Complex.normSq α + Complex.normSq β) +
          lam ^ 2 * (Complex.normSq α + Complex.normSq β + 2 * (star α * β * ip u v).re) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  have hcross : 2 * (star α * β * ip u v).re ≤ c * (Complex.normSq α + Complex.normSq β) := by
    have hle1 : (star α * β * ip u v).re ≤ ‖star α * β * ip u v‖ := Complex.re_le_norm _
    have hnorm : ‖star α * β * ip u v‖ = ‖α‖ * ‖β‖ * c := by
      simp [c]
    have ham : 2 * (‖α‖ * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
    rw [hnorm] at hle1
    have hαsq : ‖α‖ ^ 2 = Complex.normSq α := Complex.sq_norm α
    have hβsq : ‖β‖ ^ 2 = Complex.normSq β := Complex.sq_norm β
    rw [hαsq, hβsq] at ham
    nlinarith
  have hkey : 0 ≤ vecNormSq x - lam * (Complex.normSq α + Complex.normSq β) := by
    have hlam2 : lam ^ 2 * (1 + c) = lam := by
      dsimp [lam]; field_simp [ne_of_gt h1c]
    have hstep1 : lam ^ 2 * (Complex.normSq α + Complex.normSq β + 2 * (star α * β * ip u v).re) ≤
        lam ^ 2 * ((1 + c) * (Complex.normSq α + Complex.normSq β)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg lam)
    have hstep2 : lam ^ 2 * ((1 + c) * (Complex.normSq α + Complex.normSq β)) =
        lam * (Complex.normSq α + Complex.normSq β) := by
      rw [← mul_assoc, hlam2]
    linarith
  have h1clam : (1 + c) * lam = 1 := mul_inv_cancel₀ (ne_of_gt h1c)
  have hmul : 0 ≤ (1 + c) * vecNormSq x - (Complex.normSq α + Complex.normSq β) := by
    calc 0 ≤ (1 + c) * (vecNormSq x - lam * (Complex.normSq α + Complex.normSq β)) :=
          mul_nonneg (le_of_lt h1c) hkey
      _ = (1 + c) * vecNormSq x - ((1 + c) * lam) * (Complex.normSq α + Complex.normSq β) := by ring
      _ = (1 + c) * vecNormSq x - (Complex.normSq α + Complex.normSq β) := by rw [h1clam, one_mul]
  linarith

private lemma psd_two_vector_trace_bound {n : Type} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (u v : n → ℂ)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    (star u ⬝ᵥ X.mulVec u).re + (star v ⬝ᵥ X.mulVec v).re ≤
      (1 + ‖ip u v‖) * X.trace.re := by
  obtain ⟨w, rfl⟩ := spectral_outer_decomp hX
  have hsum_u : (star u ⬝ᵥ (∑ b, outer (w b)).mulVec u).re =
      ∑ b, Complex.normSq (ip u (w b)) := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dotProduct_outer_mulVec, Complex.ofReal_re]
    rw [← Complex.normSq_conj, ← Complex.star_def, ip_conj_symm]
  have hsum_v : (star v ⬝ᵥ (∑ b, outer (w b)).mulVec v).re =
      ∑ b, Complex.normSq (ip v (w b)) := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dotProduct_outer_mulVec, Complex.ofReal_re]
    rw [← Complex.normSq_conj, ← Complex.star_def, ip_conj_symm]
  have htr : (∑ b, outer (w b)).trace.re = ∑ b, vecNormSq (w b) := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [trace_outer, Complex.ofReal_re]
  rw [hsum_u, hsum_v, htr, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => rankOne_pair_bound u v (w b) hu hv

private noncomputable def dfkTerm {n : Type} [Fintype n] (D : ℝ) (A : Matrix n n ℂ)
    (v : n → ℂ) : Matrix n n ℂ :=
  if vecNormSq v = 0 then 0
  else
    (vecNormSq v : ℂ) • A +
      (Real.sqrt D : ℂ) • (A * outer v + outer v * A) +
      ((D / vecNormSq v * (star v ⬝ᵥ A.mulVec v).re : ℝ) : ℂ) • outer v

private lemma dfkTerm_isHermitian {n : Type} [Fintype n] (D : ℝ) {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (v : n → ℂ) :
    (dfkTerm D A v).IsHermitian := by
  unfold dfkTerm
  split_ifs
  · exact Matrix.isHermitian_zero
  · have hH : A.IsHermitian := hA.isHermitian
    have hO : (outer v).IsHermitian := outer_isHermitian v
    have h1 : ((vecNormSq v : ℂ) • A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
    have h2 : (A * outer v + outer v * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hH.eq, hO.eq, add_comm]
    have h2' : ((Real.sqrt D : ℂ) • (A * outer v + outer v * A)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h2.eq]
    have h3 : (((D / vecNormSq v * (star v ⬝ᵥ A.mulVec v).re : ℝ) : ℂ) • outer v).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hO.eq]
    exact (h1.add h2').add h3

private lemma dfkTerm_posSemidef {n : Type} [Fintype n] {D : ℝ} (hD : 0 ≤ D)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (v : n → ℂ) :
    (dfkTerm D A v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨dfkTerm_isHermitian D hA v, fun x => ?_⟩
  unfold dfkTerm
  split_ifs with hv
  · simp
  · have hv_pos : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm hv)
    set a : ℝ := Real.sqrt (vecNormSq v)
    set b : ℂ := ((Real.sqrt D / a : ℝ) : ℂ) * ip v x
    set y : n → ℂ := fun i => (a : ℂ) * x i + b * v i
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hv_pos
    have ha_sq : a * a = vecNormSq v := Real.mul_self_sqrt (le_of_lt hv_pos)
    have hD_sq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD
    have hy : star y ⬝ᵥ A.mulVec y =
        star x ⬝ᵥ ((vecNormSq v : ℂ) • A +
          (Real.sqrt D : ℂ) • (A * outer v + outer v * A) +
          ((D / vecNormSq v * (star v ⬝ᵥ A.mulVec v).re : ℝ) : ℂ) • outer v).mulVec x := by
      have h1 : y = (a : ℂ) • x + b • v := by funext i; simp [y]
      rw [h1, star_add, star_smul, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      rw [dotProduct_outer_mulVec]
      have hAO : star x ⬝ᵥ (A * outer v).mulVec x = ip v x * (star x ⬝ᵥ A.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, outer_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hOA : star x ⬝ᵥ (outer v * A).mulVec x = star (ip v x) * (star v ⬝ᵥ A.mulVec x) := by
        rw [← Matrix.mulVec_mulVec, outer_mulVec, dotProduct_smul, smul_eq_mul]
        have hxv : star x ⬝ᵥ v = star (ip v x) := (ip_conj_symm v x).symm
        rw [hxv, mul_comm]; rfl
      rw [hAO, hOA, Complex.ofReal_mul, ← psd_dotProduct_re_eq hA v]
      have haa : (a : ℂ) * (a : ℂ) = (vecNormSq v : ℂ) := by
        rw [← Complex.ofReal_mul, ha_sq]
      have hab : (a : ℂ) * b = (Real.sqrt D : ℂ) * ip v x := by
        dsimp [b]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ (ne_of_gt ha_pos)]
      have hba : (starRingEnd ℂ) b * (a : ℂ) = (Real.sqrt D : ℂ) * star (ip v x) := by
        dsimp [b]
        rw [map_mul, Complex.conj_ofReal, mul_right_comm, ← Complex.ofReal_mul,
          div_mul_cancel₀ _ (ne_of_gt ha_pos)]
      have hbb : (starRingEnd ℂ) b * b = ((D / vecNormSq v : ℝ) : ℂ) * (Complex.normSq (ip v x) : ℂ) := by
        dsimp [b]
        rw [map_mul, Complex.conj_ofReal]
        have hrat : ((Real.sqrt D / a : ℝ) : ℂ) * ((Real.sqrt D / a : ℝ) : ℂ) =
            ((D / vecNormSq v : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          rw [div_mul_div_comm, hD_sq, ha_sq]
        calc ((Real.sqrt D / a : ℝ) : ℂ) * (starRingEnd ℂ) (ip v x) * (((Real.sqrt D / a : ℝ) : ℂ) * ip v x)
            = (((Real.sqrt D / a : ℝ) : ℂ) * ((Real.sqrt D / a : ℝ) : ℂ)) * (ip v x * (starRingEnd ℂ) (ip v x)) := by ring
          _ = ((D / vecNormSq v : ℝ) : ℂ) * (Complex.normSq (ip v x) : ℂ) := by
              rw [hrat, Complex.mul_conj]
      calc (a : ℂ) * ((a : ℂ) * (star x ⬝ᵥ A.mulVec x) +
              (starRingEnd ℂ) b * (star v ⬝ᵥ A.mulVec x)) +
            b * ((a : ℂ) * (star x ⬝ᵥ A.mulVec v) +
              (starRingEnd ℂ) b * (star v ⬝ᵥ A.mulVec v))
          = ((a : ℂ) * (a : ℂ)) * (star x ⬝ᵥ A.mulVec x) +
            ((a : ℂ) * b) * (star x ⬝ᵥ A.mulVec v) +
            ((starRingEnd ℂ) b * (a : ℂ)) * (star v ⬝ᵥ A.mulVec x) +
            ((starRingEnd ℂ) b * b) * (star v ⬝ᵥ A.mulVec v) := by ring
        _ = (vecNormSq v : ℂ) * (star x ⬝ᵥ A.mulVec x) +
            (Real.sqrt D : ℂ) * (ip v x * (star x ⬝ᵥ A.mulVec v) +
              star (ip v x) * (star v ⬝ᵥ A.mulVec x)) +
            ((D / vecNormSq v : ℝ) : ℂ) * (star v ⬝ᵥ A.mulVec v) *
              (Complex.normSq (ip v x) : ℂ) := by
            rw [haa, hab, hba, hbb]; ring
    rw [← hy]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 y

private lemma sum_dfkTerm_left {n : Type} [Fintype n] [DecidableEq n] {p : ℕ}
    (D : ℝ) (A : Fin p → Matrix n n ℂ) (hAsum : ∑ j, A j = 1) (v : n → ℂ) :
    ∑ j, dfkTerm D (A j) v = (vecNormSq v : ℂ) • (1 : Matrix n n ℂ) +
      ((D + 2 * Real.sqrt D : ℝ) : ℂ) • outer v := by
  unfold dfkTerm
  split_ifs with hv
  · have hv0 : v = 0 := (vecNormSq_eq_zero_iff v).mp hv
    ext i j
    simp [hv0, outer, vecNormSq]
  · simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_smul]
    rw [hAsum, one_mul, mul_one]
    have hre : ∑ j, ((D / vecNormSq v * (star v ⬝ᵥ (A j).mulVec v).re : ℝ) : ℂ) = (D : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      have hvv : star v ⬝ᵥ v = (vecNormSq v : ℂ) := ip_self v
      rw [← Finset.mul_sum, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hAsum,
        Matrix.one_mulVec, hvv, Complex.ofReal_re, div_mul_cancel₀ _ hv]
    rw [hre]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

private lemma dfk_cauchy_lower {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
    (v : ι → (n → ℂ)) (hv_sum : ∑ b, outer (v b) = 1)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ((∑ b, if vecNormSq (v b) = 0 then (0 : Matrix n n ℂ)
      else (((Fintype.card n : ℝ) / vecNormSq (v b) * (star (v b) ⬝ᵥ A.mulVec (v b)).re : ℝ) : ℂ) •
        outer (v b)) - A).PosSemidef := by
  set D : ℝ := (Fintype.card n : ℝ)
  have htr : ∑ b, vecNormSq (v b) = D := by
    have h1 : (∑ b, outer (v b)).trace = (1 : Matrix n n ℂ).trace := by rw [hv_sum]
    rw [Matrix.trace_sum, Matrix.trace_one] at h1
    have h2 : ∑ b, (outer (v b)).trace = ((∑ b, vecNormSq (v b) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun b _ => trace_outer (v b)
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simpa [D] using h3
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · have hS : (∑ b, if vecNormSq (v b) = 0 then (0 : Matrix n n ℂ)
        else ((D / vecNormSq (v b) * (star (v b) ⬝ᵥ A.mulVec (v b)).re : ℝ) : ℂ) •
          outer (v b)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact Matrix.conjTranspose_zero
      · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (outer_isHermitian (v b)).eq]
    exact hS.sub hA.isHermitian
  · rw [Matrix.sub_mulVec, dotProduct_sub]
    obtain ⟨u, rfl⟩ := spectral_outer_decomp hA
    have hLHS : star x ⬝ᵥ (∑ a, outer (u a)).mulVec x =
        ((∑ a, Complex.normSq (ip (u a) x) : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dotProduct_outer_mulVec]
    have hRHS : star x ⬝ᵥ (∑ b, if vecNormSq (v b) = 0 then (0 : Matrix n n ℂ)
          else ((D / vecNormSq (v b) * (star (v b) ⬝ᵥ (∑ a, outer (u a)).mulVec (v b)).re : ℝ) : ℂ) •
            outer (v b)).mulVec x =
        ((∑ a, ∑ b, if vecNormSq (v b) = 0 then (0 : ℝ)
          else D / vecNormSq (v b) * Complex.normSq (ip (u a) (v b)) *
            Complex.normSq (ip (v b) x) : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum, Finset.sum_comm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hvb
      · simp
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_outer_mulVec,
          ← Complex.ofReal_mul]
        congr 1
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [dotProduct_outer_mulVec, Complex.ofReal_re]
    rw [hLHS, hRHS, ← Complex.ofReal_sub]
    refine ofReal_nonneg_c (sub_nonneg.mpr (Finset.sum_le_sum fun a _ => ?_))
    have hdecomp : ip (u a) x = ∑ b, ip (u a) (v b) * ip (v b) x := by
      have hx : x = ∑ b, ip (v b) x • v b := by
        calc x = (1 : Matrix n n ℂ).mulVec x := (Matrix.one_mulVec x).symm
          _ = (∑ b, outer (v b)).mulVec x := by rw [hv_sum]
          _ = ∑ b, (outer (v b)).mulVec x := Matrix.sum_mulVec _ _ _
          _ = ∑ b, ip (v b) x • v b := Finset.sum_congr rfl fun b _ => outer_mulVec (v b) x
      conv_lhs => rw [hx]
      simp only [ip, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_comm]
    have hnorm : ‖ip (u a) x‖ ≤ ∑ b, (if vecNormSq (v b) = 0 then (0 : ℝ)
        else ‖ip (u a) (v b)‖ * ‖ip (v b) x‖ / Real.sqrt (vecNormSq (v b))) *
        Real.sqrt (vecNormSq (v b)) := by
      rw [hdecomp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      split_ifs with hvb
      · have hv0 : v b = 0 := (vecNormSq_eq_zero_iff (v b)).mp hvb
        simp [hv0, ip]
      · have hpos : 0 < Real.sqrt (vecNormSq (v b)) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hvb))
        rw [div_mul_cancel₀ _ (ne_of_gt hpos), norm_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b => if vecNormSq (v b) = 0 then (0 : ℝ)
        else ‖ip (u a) (v b)‖ * ‖ip (v b) x‖ / Real.sqrt (vecNormSq (v b)))
      (fun b => Real.sqrt (vecNormSq (v b)))
    have hsq1 : ∑ b, (Real.sqrt (vecNormSq (v b))) ^ 2 = D := by
      rw [← htr]
      refine Finset.sum_congr rfl fun b _ => Real.sq_sqrt (vecNormSq_nonneg _)
    have hsq2 : (∑ b, (if vecNormSq (v b) = 0 then (0 : ℝ)
        else ‖ip (u a) (v b)‖ * ‖ip (v b) x‖ / Real.sqrt (vecNormSq (v b))) ^ 2) * D =
        ∑ b, if vecNormSq (v b) = 0 then (0 : ℝ)
          else D / vecNormSq (v b) * Complex.normSq (ip (u a) (v b)) *
            Complex.normSq (ip (v b) x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hvb
      · simp
      · rw [div_pow, mul_pow, Real.sq_sqrt (vecNormSq_nonneg _), Complex.sq_norm, Complex.sq_norm]
        ring
    rw [hsq1, hsq2] at hcs
    have hnonneg : 0 ≤ ∑ b, (if vecNormSq (v b) = 0 then (0 : ℝ)
        else ‖ip (u a) (v b)‖ * ‖ip (v b) x‖ / Real.sqrt (vecNormSq (v b))) *
        Real.sqrt (vecNormSq (v b)) := by
      refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ (Real.sqrt_nonneg _)
      split_ifs
      · exact le_rfl
      · positivity
    rw [← Complex.sq_norm]
    exact (sq_le_sq' (by linarith [norm_nonneg (ip (u a) x)]) hnorm).trans hcs

private lemma dfk_povm_bound {n : Type} [Fintype n] [DecidableEq n] {p q : ℕ}
    (hD_pos : 0 < Fintype.card n)
    (A : Fin p → Matrix n n ℂ) (B : Fin q → Matrix n n ℂ)
    (hA_psd : ∀ j, (A j).PosSemidef) (hA_sum : ∑ j, A j = 1)
    (hB_psd : ∀ k, (B k).PosSemidef) (hB_sum : ∑ k, B k = 1) :
    ∃ C : Fin p × Fin q → Matrix n n ℂ,
      (∀ jk, (C jk).PosSemidef) ∧
      ∑ jk, C jk = 1 ∧
      (∀ j, (∑ k, C (j, k) - ((1 + 1 / Real.sqrt (Fintype.card n : ℝ)) / 2 : ℝ) • A j).PosSemidef) ∧
      (∀ k, (∑ j, C (j, k) - ((1 + 1 / Real.sqrt (Fintype.card n : ℝ)) / 2 : ℝ) • B k).PosSemidef) := by
  set D : ℝ := (Fintype.card n : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr hD_pos
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  set denom : ℝ := 2 * (D + Real.sqrt D)
  have hdenom : 0 < denom := by positivity
  choose v hv using fun k => spectral_outer_decomp (hB_psd k)
  have hv_all : ∑ kb : Fin q × n, outer (v kb.1 kb.2) = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ k, ∑ b, outer (v k b) = ∑ k, B k := Finset.sum_congr rfl fun k _ => (hv k).symm
      _ = 1 := hB_sum
  set C : Fin p × Fin q → Matrix n n ℂ := fun jk =>
    denom⁻¹ • ∑ b : n, dfkTerm D (A jk.1) (v jk.2 b)
  have hcoeff : (D + 2 * Real.sqrt D + 1) / denom = (1 + 1 / Real.sqrt D) / 2 := by
    have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (le_of_lt hD)
    dsimp [denom]
    field_simp [ne_of_gt hsqD, ne_of_gt (show 0 < D + Real.sqrt D by linarith)]
    nlinarith
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro jk
    refine (psd_sum Finset.univ _ fun b _ =>
      dfkTerm_posSemidef (le_of_lt hD) (hA_psd jk.1) (v jk.2 b)).smul
      (inv_nonneg.mpr (le_of_lt hdenom))
  · rw [Fintype.sum_prod_type]
    calc ∑ j, ∑ k, C (j, k)
        = denom⁻¹ • ∑ k, ∑ b, ∑ j, dfkTerm D (A j) (v k b) := by
            simp only [C, ← Finset.smul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = denom⁻¹ • ∑ k, ∑ b, ((vecNormSq (v k b) : ℂ) • (1 : Matrix n n ℂ) +
            ((D + 2 * Real.sqrt D : ℝ) : ℂ) • outer (v k b)) := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
              sum_dfkTerm_left D A hA_sum (v k b)
      _ = denom⁻¹ • ((D : ℂ) • (1 : Matrix n n ℂ) + ((D + 2 * Real.sqrt D : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
            congr 1
            simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
            have hsum_v : ∑ k, ∑ b, outer (v k b) = 1 := by
              rw [← Fintype.sum_prod_type (f := fun kb : Fin q × n => outer (v kb.1 kb.2))]
              exact hv_all
            have hsum_n : ∑ k, ∑ b, (vecNormSq (v k b) : ℂ) = (D : ℂ) := by
              have h1 := congrArg Matrix.trace hsum_v
              rw [Matrix.trace_one, Matrix.trace_sum] at h1
              have hD_c : (D : ℂ) = (Fintype.card n : ℂ) := Complex.ofReal_natCast _
              rw [hD_c, ← h1]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.trace_sum]
              exact Finset.sum_congr rfl fun b _ => (trace_outer (v k b)).symm
            rw [hsum_v, hsum_n]
      _ = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul,
                Complex.real_smul, denom]
              push_cast
              have hd : (2 * (D + Real.sqrt D) : ℂ) ≠ 0 := by
                exact_mod_cast ne_of_gt hdenom
              field_simp [hd]
              ring
            · simp [hij]
  · intro j
    have hsum_C : ∑ k, C (j, k) =
        denom⁻¹ • (((D + 2 * Real.sqrt D : ℝ) : ℂ) • A j +
          ∑ kb : Fin q × n, if vecNormSq (v kb.1 kb.2) = 0 then (0 : Matrix n n ℂ)
            else ((D / vecNormSq (v kb.1 kb.2) *
              (star (v kb.1 kb.2) ⬝ᵥ (A j).mulVec (v kb.1 kb.2)).re : ℝ) : ℂ) •
              outer (v kb.1 kb.2)) := by
      simp only [C, ← Finset.smul_sum]
      congr 1
      rw [← Fintype.sum_prod_type (f := fun kb : Fin q × n => dfkTerm D (A j) (v kb.1 kb.2))]
      have hterm : ∀ kb : Fin q × n,
          dfkTerm D (A j) (v kb.1 kb.2) =
            (vecNormSq (v kb.1 kb.2) : ℂ) • A j +
            (Real.sqrt D : ℂ) • (A j * outer (v kb.1 kb.2) + outer (v kb.1 kb.2) * A j) +
            (if vecNormSq (v kb.1 kb.2) = 0 then (0 : Matrix n n ℂ)
              else ((D / vecNormSq (v kb.1 kb.2) *
                (star (v kb.1 kb.2) ⬝ᵥ (A j).mulVec (v kb.1 kb.2)).re : ℝ) : ℂ) •
                outer (v kb.1 kb.2)) := by
        intro kb
        unfold dfkTerm
        split_ifs with hvb
        · have hv0 : v kb.1 kb.2 = 0 := (vecNormSq_eq_zero_iff _).mp hvb
          have houter0 : outer (v kb.1 kb.2) = 0 := by rw [hv0]; ext i' j'; simp [outer]
          rw [hvb, houter0]; simp
        · rfl
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
        ← Finset.mul_sum, ← Finset.sum_mul, hv_all, mul_one, one_mul]
      have hsum_n : ∑ kb : Fin q × n, (vecNormSq (v kb.1 kb.2) : ℂ) = (D : ℂ) := by
        have h1 := congrArg Matrix.trace hv_all
        rw [Matrix.trace_one, Matrix.trace_sum] at h1
        have hD_c : (D : ℂ) = (Fintype.card n : ℂ) := Complex.ofReal_natCast _
        rw [hD_c, ← h1]
        exact Finset.sum_congr rfl fun kb _ => (trace_outer (v kb.1 kb.2)).symm
      rw [hsum_n]
      congr 1
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hsum_C, ← hcoeff]
    have hdiff : denom⁻¹ • (((D + 2 * Real.sqrt D : ℝ) : ℂ) • A j +
          ∑ kb : Fin q × n, if vecNormSq (v kb.1 kb.2) = 0 then (0 : Matrix n n ℂ)
            else ((D / vecNormSq (v kb.1 kb.2) *
              (star (v kb.1 kb.2) ⬝ᵥ (A j).mulVec (v kb.1 kb.2)).re : ℝ) : ℂ) •
              outer (v kb.1 kb.2)) -
        ((D + 2 * Real.sqrt D + 1) / denom : ℝ) • A j =
        denom⁻¹ • ((∑ kb : Fin q × n, if vecNormSq (v kb.1 kb.2) = 0 then (0 : Matrix n n ℂ)
            else ((D / vecNormSq (v kb.1 kb.2) *
              (star (v kb.1 kb.2) ⬝ᵥ (A j).mulVec (v kb.1 kb.2)).re : ℝ) : ℂ) •
              outer (v kb.1 kb.2)) - A j) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
        smul_eq_mul]
      push_cast
      ring
    rw [hdiff]
    exact (dfk_cauchy_lower (fun kb : Fin q × n => v kb.1 kb.2) hv_all (hA_psd j)).smul
      (inv_nonneg.mpr (le_of_lt hdenom))
  · intro k
    have hsum_C : ∑ j, C (j, k) =
        denom⁻¹ • (∑ b, ((vecNormSq (v k b) : ℂ) • (1 : Matrix n n ℂ) +
          ((D + 2 * Real.sqrt D : ℝ) : ℂ) • outer (v k b))) := by
      simp only [C, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => sum_dfkTerm_left D A hA_sum (v k b)
    rw [hsum_C, ← hcoeff]
    have hdiff : denom⁻¹ • (∑ b, ((vecNormSq (v k b) : ℂ) • (1 : Matrix n n ℂ) +
          ((D + 2 * Real.sqrt D : ℝ) : ℂ) • outer (v k b))) -
        ((D + 2 * Real.sqrt D + 1) / denom : ℝ) • B k =
        denom⁻¹ • (∑ b, ((vecNormSq (v k b) : ℂ) • (1 : Matrix n n ℂ) - outer (v k b))) := by
      rw [hv k]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    rw [hdiff]
    exact (psd_sum Finset.univ _ fun b _ => outer_le_vecNormSq_smul_one (v k b)).smul
      (inv_nonneg.mpr (le_of_lt hdenom))

private lemma psd_eq_zero_of_add_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A + B = 0) :
    A = 0 := by
  obtain ⟨u, rfl⟩ := spectral_outer_decomp hA
  have hzero : ∀ b, u b = 0 := by
    intro b
    have h1 : star (u b) ⬝ᵥ (∑ a, outer (u a) + B).mulVec (u b) = 0 := by
      rw [hAB, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add] at h1
    have h1re := congrArg Complex.re h1
    rw [Complex.add_re, Complex.zero_re] at h1re
    have hBre : 0 ≤ (star (u b) ⬝ᵥ B.mulVec (u b)).re := psd_dotProduct_re_nonneg hB (u b)
    have hAre : 0 ≤ (star (u b) ⬝ᵥ (∑ a, outer (u a)).mulVec (u b)).re :=
      psd_dotProduct_re_nonneg (psd_sum Finset.univ _ fun a _ => outer_posSemidef (u a)) (u b)
    have hA0 : (star (u b) ⬝ᵥ (∑ a, outer (u a)).mulVec (u b)).re = 0 := by linarith
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hA0
    have hb0 : (star (u b) ⬝ᵥ (outer (u b)).mulVec (u b)).re = 0 := by
      have hle := Finset.single_le_sum
        (fun a (_ : a ∈ Finset.univ) => psd_dotProduct_re_nonneg (outer_posSemidef (u a)) (u b))
        (Finset.mem_univ b)
      have hge := psd_dotProduct_re_nonneg (outer_posSemidef (u b)) (u b)
      linarith
    rw [dotProduct_outer_mulVec, Complex.ofReal_re, ip_self, Complex.normSq_ofReal] at hb0
    have hns : vecNormSq (u b) = 0 := mul_self_eq_zero.mp hb0
    exact (vecNormSq_eq_zero_iff (u b)).mp hns
  have houter0 : ∀ b, outer (u b) = 0 := fun b => by
    rw [hzero b]; ext i j; simp [outer]
  simp [houter0]

private lemma psd_sum_eq_zero_iff {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
    [DecidableEq ι] {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).PosSemidef) (hsum : ∑ i, A i = 0) :
    ∀ i, A i = 0 := by
  intro i
  have hsplit : A i + ∑ j ∈ Finset.univ.erase i, A j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
  exact psd_eq_zero_of_add_eq_zero (hA i)
    (psd_sum _ _ fun j _ => hA j) hsplit

private lemma psd_support_projection {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ (Mhalf Mpinv P : Matrix n n ℂ),
      Mhalf.IsHermitian ∧ Mpinv.IsHermitian ∧ P.IsHermitian ∧
      (1 - P).PosSemidef ∧
      Mhalf * Mhalf = M ∧
      Mhalf * Mpinv = P ∧
      Mpinv * Mhalf = P ∧
      Mhalf * (1 - P) = 0 ∧
      (1 - P) * Mhalf = 0 ∧
      (∀ A : Matrix n n ℂ, A.PosSemidef → (M - A).PosSemidef → P * A * P = A) := by
  have hH : M.IsHermitian := hM.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary.val
  have hUU : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  let dHalf : n → ℂ := fun i => (Real.sqrt (ev i) : ℂ)
  let dPinv : n → ℂ := fun i => if ev i = 0 then 0 else ((Real.sqrt (ev i))⁻¹ : ℂ)
  let dProj : n → ℂ := fun i => if ev i = 0 then 0 else 1
  let dCompl : n → ℂ := fun i => if ev i = 0 then 1 else 0
  let Mhalf : Matrix n n ℂ := U * Matrix.diagonal dHalf * U.conjTranspose
  let Mpinv : Matrix n n ℂ := U * Matrix.diagonal dPinv * U.conjTranspose
  let P : Matrix n n ℂ := U * Matrix.diagonal dProj * U.conjTranspose
  have hM_eq : M = U * Matrix.diagonal (fun i => (ev i : ℂ)) * U.conjTranspose := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, ev, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Matrix.star_eq_conjTranspose] using hs
  have hconj : ∀ (d : n → ℂ), (∀ i, star (d i) = d i) →
      (U * Matrix.diagonal d * U.conjTranspose).IsHermitian := by
    intro d hd
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hdiag : (Matrix.diagonal (star d)) = Matrix.diagonal d := by
      congr 1; funext i; exact hd i
    rw [hdiag, Matrix.mul_assoc]
  have hmul : ∀ (d₁ d₂ : n → ℂ),
      (U * Matrix.diagonal d₁ * U.conjTranspose) * (U * Matrix.diagonal d₂ * U.conjTranspose) =
        U * Matrix.diagonal (d₁ * d₂) * U.conjTranspose := by
    intro d₁ d₂
    calc (U * Matrix.diagonal d₁ * U.conjTranspose) * (U * Matrix.diagonal d₂ * U.conjTranspose)
        = U * Matrix.diagonal d₁ * (U.conjTranspose * U) * Matrix.diagonal d₂ * U.conjTranspose := by
            simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * U.conjTranspose := by
            rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (d₁ * d₂) * U.conjTranspose := by
            rw [Matrix.diagonal_mul_diagonal]; rfl
  have h1P : 1 - P = U * Matrix.diagonal dCompl * U.conjTranspose := by
    have h1 : (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * U.conjTranspose := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have hsub : Matrix.diagonal (fun _ : n => (1 : ℂ)) - Matrix.diagonal dProj =
        Matrix.diagonal dCompl := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hev : ev i = 0 <;> simp [dProj, dCompl, hev]
      · simp [hij]
    calc 1 - P
        = U * Matrix.diagonal (fun _ => (1 : ℂ)) * U.conjTranspose -
            U * Matrix.diagonal dProj * U.conjTranspose := by rw [← h1]
      _ = (U * Matrix.diagonal (fun _ => (1 : ℂ)) - U * Matrix.diagonal dProj) * U.conjTranspose := by
            rw [Matrix.sub_mul]
      _ = U * (Matrix.diagonal (fun _ => (1 : ℂ)) - Matrix.diagonal dProj) * U.conjTranspose := by
            rw [Matrix.mul_sub]
      _ = U * Matrix.diagonal dCompl * U.conjTranspose := by rw [hsub]
  refine ⟨Mhalf, Mpinv, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hconj dHalf fun i => by simp [dHalf]
  · exact hconj dPinv fun i => by
      by_cases hev : ev i = 0 <;> simp [dPinv, hev]
  · exact hconj dProj fun i => by
      by_cases hev : ev i = 0 <;> simp [dProj, hev]
  · rw [h1P]
    have hdiag_psd : (Matrix.diagonal dCompl).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      by_cases hev : ev i = 0
      · simp only [dCompl, hev, ite_true]; exact ofReal_nonneg_c zero_le_one
      · simp [dCompl, hev]
    exact hdiag_psd.mul_mul_conjTranspose_same U
  · rw [hmul, hM_eq]
    have hd : dHalf * dHalf = fun i => (ev i : ℂ) := by
      funext i
      simp only [Pi.mul_apply, dHalf]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
    rw [hd]
  · rw [hmul]
    have hd : dHalf * dPinv = dProj := by
      funext i
      simp only [Pi.mul_apply, dHalf, dPinv, dProj]
      split_ifs with hev
      · simp
      · have hpos : 0 < Real.sqrt (ev i) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (hM.eigenvalues_nonneg i) (Ne.symm hev))
        exact mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hpos)
    rw [hd]
  · rw [hmul]
    have hd : dPinv * dHalf = dProj := by
      funext i
      simp only [Pi.mul_apply, dHalf, dPinv, dProj]
      split_ifs with hev
      · simp
      · have hpos : 0 < Real.sqrt (ev i) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (hM.eigenvalues_nonneg i) (Ne.symm hev))
        exact inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hpos)
    rw [hd]
  · rw [h1P, hmul]
    have hd : dHalf * dCompl = fun _ => 0 := by
      funext i; simp only [Pi.mul_apply, dHalf, dCompl]
      split_ifs with hev <;> simp [hev]
    rw [hd, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  · rw [h1P, hmul]
    have hd : dCompl * dHalf = fun _ => 0 := by
      funext i; simp only [Pi.mul_apply, dHalf, dCompl]
      split_ifs with hev <;> simp [hev]
    rw [hd, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  · intro A hA hMA
    have h1PM : (1 - P) * M * (1 - P) = 0 := by
      rw [h1P, hM_eq, hmul, hmul]
      have hd : dCompl * (fun i => (ev i : ℂ)) * dCompl = fun _ => 0 := by
        funext i; simp only [Pi.mul_apply, dCompl]
        split_ifs with hev <;> simp [hev]
      rw [hd, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    have h1P_herm : (1 - P).IsHermitian :=
      Matrix.isHermitian_one.sub (hconj dProj fun i => by by_cases hev : ev i = 0 <;> simp [dProj, hev])
    have hA1P_psd : ((1 - P) * A * (1 - P)).PosSemidef := by
      have h := hA.mul_mul_conjTranspose_same (1 - P)
      rwa [h1P_herm.eq] at h
    have hMA1P_psd : ((1 - P) * (M - A) * (1 - P)).PosSemidef := by
      have h := hMA.mul_mul_conjTranspose_same (1 - P)
      rwa [h1P_herm.eq] at h
    have hsum0 : (1 - P) * A * (1 - P) + (1 - P) * (M - A) * (1 - P) = 0 := by
      calc (1 - P) * A * (1 - P) + (1 - P) * (M - A) * (1 - P)
          = (1 - P) * (A + (M - A)) * (1 - P) := by
              rw [Matrix.mul_add, Matrix.add_mul]
        _ = (1 - P) * M * (1 - P) := by rw [add_sub_cancel]
        _ = 0 := h1PM
    have h1PA1P : (1 - P) * A * (1 - P) = 0 := psd_eq_zero_of_add_eq_zero hA1P_psd hMA1P_psd hsum0
    have hA1P : A * (1 - P) = 0 := by
      obtain ⟨u, rfl⟩ := spectral_outer_decomp hA
      have hu0 : ∀ a, ∀ x, ip (u a) ((1 - P).mulVec x) = 0 := by
        intro a x
        have h1 : star ((1 - P).mulVec x) ⬝ᵥ (∑ b, outer (u b)).mulVec ((1 - P).mulVec x) = 0 := by
          have h2 : star x ⬝ᵥ ((1 - P) * (∑ b, outer (u b)) * (1 - P)).mulVec x = 0 := by
            rw [h1PA1P, Matrix.zero_mulVec, dotProduct_zero]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec] at h2
          have h3 : Matrix.vecMul (star x) (1 - P) = star ((1 - P).mulVec x) := by
            rw [← h1P_herm.eq, ← Matrix.star_mulVec, h1P_herm.eq]
          rwa [h3] at h2
        rw [Matrix.sum_mulVec, dotProduct_sum] at h1
        have hre := congrArg Complex.re h1
        rw [Complex.re_sum, Complex.zero_re] at hre
        have ha0 : (star ((1 - P).mulVec x) ⬝ᵥ (outer (u a)).mulVec ((1 - P).mulVec x)).re = 0 := by
          have hle := Finset.single_le_sum
            (fun b (_ : b ∈ Finset.univ) =>
              psd_dotProduct_re_nonneg (outer_posSemidef (u b)) ((1 - P).mulVec x))
            (Finset.mem_univ a)
          have hge := psd_dotProduct_re_nonneg (outer_posSemidef (u a)) ((1 - P).mulVec x)
          linarith
        rw [dotProduct_outer_mulVec, Complex.ofReal_re] at ha0
        exact Complex.normSq_eq_zero.mp ha0
      ext i j
      have hcol : ((∑ a, outer (u a)) * (1 - P)).mulVec (Pi.single j 1) i = 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
        simp only [Finset.sum_apply, outer_mulVec, hu0, zero_smul, Pi.zero_apply,
          Finset.sum_const_zero]
      simpa [Matrix.mulVec_single] using hcol
    have h1PA : (1 - P) * A = 0 := by
      have h := congrArg Matrix.conjTranspose hA1P
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hA.isHermitian.eq, h1P_herm.eq] at h
      exact h
    have hAP : A * P = A := by
      have hsub : A - A * P = 0 := by
        calc A - A * P = A * 1 - A * P := by rw [Matrix.mul_one]
          _ = A * (1 - P) := (Matrix.mul_sub A 1 P).symm
          _ = 0 := hA1P
      exact (sub_eq_zero.mp hsub).symm
    have hPA : P * A = A := by
      have hsub : A - P * A = 0 := by
        calc A - P * A = 1 * A - P * A := by rw [Matrix.one_mul]
          _ = (1 - P) * A := (Matrix.sub_mul 1 P A).symm
          _ = 0 := h1PA
      exact (sub_eq_zero.mp hsub).symm
    rw [hPA, hAP]

private lemma upper_bound_proof (d₀ d₁ p q : ℕ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (hp : 0 < p) (hq : 0 < q)
    (A : Fin p → SedlakTesterMax.Effect d₀ d₁)
    (B : Fin q → SedlakTesterMax.Effect d₀ d₁)
    (ρ : SedlakTesterMax.Input d₀)
    (hρ : SedlakTesterMax.IsDensity ρ)
    (hA : SedlakTesterMax.HasNormalization A ρ)
    (hB : SedlakTesterMax.HasNormalization B ρ) :
    SedlakTesterMax.CompatibleAt (SedlakTesterMax.bound d₀ d₁) A B := by
  set M : SedlakTesterMax.Effect d₀ d₁ := Matrix.kronecker (1 : SedlakTesterMax.Input d₁) ρ
  have hM : M.PosSemidef := Matrix.PosSemidef.one.kronecker hρ.1
  obtain ⟨Mhalf, Mpinv, P, hMhalfH, hMpinvH, _hPH, h1P_psd, hMhMh, hMhMp, hMpMh, hMh1P, h1PMh, hPAP⟩ :=
    psd_support_projection hM
  have hA_le_M : ∀ j, (M - A j).PosSemidef := by
    intro j
    have hsplit : M - A j = ∑ j' ∈ Finset.univ.erase j, A j' := by
      rw [show M = ∑ j', A j' from hA.2.symm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        add_sub_cancel_left]
    rw [hsplit]
    exact psd_sum _ _ fun j' _ => hA.1 j'
  have hB_le_M : ∀ k, (M - B k).PosSemidef := by
    intro k
    have hsplit : M - B k = ∑ k' ∈ Finset.univ.erase k, B k' := by
      rw [show M = ∑ k', B k' from hB.2.symm, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        add_sub_cancel_left]
    rw [hsplit]
    exact psd_sum _ _ fun k' _ => hB.1 k'
  let j0 : Fin p := ⟨0, hp⟩
  let k0 : Fin q := ⟨0, hq⟩
  let A' : Fin p → SedlakTesterMax.Effect d₀ d₁ :=
    fun j => Mpinv * A j * Mpinv + if j = j0 then 1 - P else 0
  let B' : Fin q → SedlakTesterMax.Effect d₀ d₁ :=
    fun k => Mpinv * B k * Mpinv + if k = k0 then 1 - P else 0
  have hA'_psd : ∀ j, (A' j).PosSemidef := by
    intro j
    have h1 : (Mpinv * A j * Mpinv).PosSemidef := by
      have h := (hA.1 j).mul_mul_conjTranspose_same Mpinv
      rwa [hMpinvH.eq] at h
    have h2 : (if j = j0 then 1 - P else 0).PosSemidef := by
      split_ifs
      · exact h1P_psd
      · exact Matrix.PosSemidef.zero
    exact h1.add h2
  have hB'_psd : ∀ k, (B' k).PosSemidef := by
    intro k
    have h1 : (Mpinv * B k * Mpinv).PosSemidef := by
      have h := (hB.1 k).mul_mul_conjTranspose_same Mpinv
      rwa [hMpinvH.eq] at h
    have h2 : (if k = k0 then 1 - P else 0).PosSemidef := by
      split_ifs
      · exact h1P_psd
      · exact Matrix.PosSemidef.zero
    exact h1.add h2
  have hMpMMp : Mpinv * M * Mpinv = P := by
    calc Mpinv * M * Mpinv = Mpinv * (Mhalf * Mhalf) * Mpinv := by rw [hMhMh]
      _ = (Mpinv * Mhalf) * (Mhalf * Mpinv) := by simp [Matrix.mul_assoc]
      _ = P * P := by rw [hMpMh, hMhMp]
      _ = P := by
          have h1 : P * Mhalf = Mhalf := by
            have hsub : Mhalf - P * Mhalf = 0 := by
              calc Mhalf - P * Mhalf = 1 * Mhalf - P * Mhalf := by rw [Matrix.one_mul]
                _ = (1 - P) * Mhalf := (Matrix.sub_mul 1 P Mhalf).symm
                _ = 0 := h1PMh
            exact (sub_eq_zero.mp hsub).symm
          calc P * P = P * (Mhalf * Mpinv) := by rw [hMhMp]
            _ = (P * Mhalf) * Mpinv := by rw [Matrix.mul_assoc]
            _ = Mhalf * Mpinv := by rw [h1]
            _ = P := hMhMp
  have hA'_sum : ∑ j, A' j = 1 := by
    calc ∑ j, A' j
        = (∑ j, Mpinv * A j * Mpinv) + ∑ j, (if j = j0 then 1 - P else 0) :=
            Finset.sum_add_distrib
      _ = Mpinv * (∑ j, A j) * Mpinv + (1 - P) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_ite_eq']
            simp
      _ = Mpinv * M * Mpinv + (1 - P) := by rw [hA.2]
      _ = P + (1 - P) := by rw [hMpMMp]
      _ = 1 := add_sub_cancel _ _
  have hB'_sum : ∑ k, B' k = 1 := by
    calc ∑ k, B' k
        = (∑ k, Mpinv * B k * Mpinv) + ∑ k, (if k = k0 then 1 - P else 0) :=
            Finset.sum_add_distrib
      _ = Mpinv * (∑ k, B k) * Mpinv + (1 - P) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_ite_eq']
            simp
      _ = Mpinv * M * Mpinv + (1 - P) := by rw [hB.2]
      _ = P + (1 - P) := by rw [hMpMMp]
      _ = 1 := add_sub_cancel _ _
  have hcard : Fintype.card (SedlakTesterMax.JointIndex d₀ d₁) = d₁ * d₀ := by
    simp [SedlakTesterMax.JointIndex]
  have hD_pos : 0 < Fintype.card (SedlakTesterMax.JointIndex d₀ d₁) := by
    rw [hcard]; exact Nat.mul_pos hd₁ hd₀
  obtain ⟨C', hC'_psd, hC'_sum, hC'_A, hC'_B⟩ :=
    dfk_povm_bound hD_pos A' B' hA'_psd hA'_sum hB'_psd hB'_sum
  set w : ℝ := SedlakTesterMax.bound d₀ d₁
  have h1w : 1 - w = (1 + 1 / Real.sqrt (Fintype.card (SedlakTesterMax.JointIndex d₀ d₁) : ℝ)) / 2 := by
    rw [hcard]; unfold w SedlakTesterMax.bound; ring
  let C : Fin p × Fin q → SedlakTesterMax.Effect d₀ d₁ :=
    fun jk => Mhalf * C' jk * Mhalf
  have hC_psd : ∀ jk, (C jk).PosSemidef := fun jk => by
    have h := (hC'_psd jk).mul_mul_conjTranspose_same Mhalf
    rwa [hMhalfH.eq] at h
  have hC_sum : ∑ jk, C jk = M := by
    simp only [C, ← Finset.mul_sum, ← Finset.sum_mul, hC'_sum, Matrix.mul_one, hMhMh]
  have hMhA' : ∀ j, Mhalf * A' j * Mhalf = A j := by
    intro j
    calc Mhalf * A' j * Mhalf
        = Mhalf * (Mpinv * A j * Mpinv) * Mhalf +
            Mhalf * (if j = j0 then 1 - P else 0) * Mhalf := by
            simp only [A', Matrix.mul_add, Matrix.add_mul]
      _ = (Mhalf * Mpinv) * A j * (Mpinv * Mhalf) + 0 := by
            congr 1
            · simp [Matrix.mul_assoc]
            · split_ifs
              · rw [hMh1P, Matrix.zero_mul]
              · simp
      _ = P * A j * P := by rw [add_zero, hMhMp, hMpMh]
      _ = A j := hPAP (A j) (hA.1 j) (hA_le_M j)
  have hMhB' : ∀ k, Mhalf * B' k * Mhalf = B k := by
    intro k
    calc Mhalf * B' k * Mhalf
        = Mhalf * (Mpinv * B k * Mpinv) * Mhalf +
            Mhalf * (if k = k0 then 1 - P else 0) * Mhalf := by
            simp only [B', Matrix.mul_add, Matrix.add_mul]
      _ = (Mhalf * Mpinv) * B k * (Mpinv * Mhalf) + 0 := by
            congr 1
            · simp [Matrix.mul_assoc]
            · split_ifs
              · rw [hMh1P, Matrix.zero_mul]
              · simp
      _ = P * B k * P := by rw [add_zero, hMhMp, hMpMh]
      _ = B k := hPAP (B k) (hB.1 k) (hB_le_M k)
  have hC_A_ge : ∀ j, (∑ k, C (j, k) - (1 - w) • A j).PosSemidef := by
    intro j
    have h1 : ∑ k, C (j, k) - (1 - w) • A j =
        Mhalf * (∑ k, C' (j, k) - (1 - w) • A' j) * Mhalf := by
      simp only [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, hMhA']
    rw [h1, h1w]
    have h := (hC'_A j).mul_mul_conjTranspose_same Mhalf
    rwa [hMhalfH.eq] at h
  have hC_B_ge : ∀ k, (∑ j, C (j, k) - (1 - w) • B k).PosSemidef := by
    intro k
    have h1 : ∑ j, C (j, k) - (1 - w) • B k =
        Mhalf * (∑ j, C' (j, k) - (1 - w) • B' k) * Mhalf := by
      simp only [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, hMhB']
    rw [h1, h1w]
    have h := (hC'_B k).mul_mul_conjTranspose_same Mhalf
    rwa [hMhalfH.eq] at h
  have hC_tester : SedlakTesterMax.IsTester C := ⟨ρ, hρ, hC_psd, hC_sum⟩
  by_cases hw : w = 0
  · refine ⟨A, B, C, ⟨ρ, hρ, hA⟩, ⟨ρ, hρ, hB⟩, hC_tester, ?_, ?_⟩
    · have hsum0 : ∑ j, (∑ k, C (j, k) - (1 - w) • A j) = 0 := by
        rw [Finset.sum_sub_distrib, ← Fintype.sum_prod_type, hC_sum, hw, sub_zero,
          ← Finset.smul_sum, one_smul, hA.2, sub_self]
      have hall := psd_sum_eq_zero_iff hC_A_ge hsum0
      intro j
      have hj := hall j
      rw [hw, sub_zero, one_smul, sub_eq_zero] at hj
      rw [hw, sub_zero, one_smul, zero_smul, add_zero]
      exact hj
    · have hsum0 : ∑ k, (∑ j, C (j, k) - (1 - w) • B k) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Fintype.sum_prod_type, hC_sum, hw,
          sub_zero, ← Finset.smul_sum, one_smul, hB.2, sub_self]
      have hall := psd_sum_eq_zero_iff hC_B_ge hsum0
      intro k
      have hk := hall k
      rw [hw, sub_zero, one_smul, sub_eq_zero] at hk
      rw [hw, sub_zero, one_smul, zero_smul, add_zero]
      exact hk
  · have hw_nonneg : 0 ≤ w := by
      unfold w SedlakTesterMax.bound
      have h1 : (1 : ℝ) ≤ Real.sqrt (↑(d₁ * d₀) : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast Nat.mul_pos hd₁ hd₀
      have h2 : 1 / Real.sqrt (↑(d₁ * d₀) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
      linarith
    have hw_pos : 0 < w := lt_of_le_of_ne hw_nonneg (Ne.symm hw)
    let E : Fin p → SedlakTesterMax.Effect d₀ d₁ :=
      fun j => w⁻¹ • (∑ k, C (j, k) - (1 - w) • A j)
    let F : Fin q → SedlakTesterMax.Effect d₀ d₁ :=
      fun k => w⁻¹ • (∑ j, C (j, k) - (1 - w) • B k)
    have hE_psd : ∀ j, (E j).PosSemidef := fun j =>
      (hC_A_ge j).smul (inv_nonneg.mpr (le_of_lt hw_pos))
    have hF_psd : ∀ k, (F k).PosSemidef := fun k =>
      (hC_B_ge k).smul (inv_nonneg.mpr (le_of_lt hw_pos))
    have hE_sum : ∑ j, E j = M := by
      simp only [E, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Fintype.sum_prod_type, hC_sum,
        hA.2]
      ext a b
      simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
      have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hw_pos
      push_cast
      field_simp [hwc]
      ring
    have hF_sum : ∑ k, F k = M := by
      have hC_comm : ∑ k, ∑ j, C (j, k) = M := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hC_sum
      simp only [F, ← Finset.smul_sum, Finset.sum_sub_distrib, hC_comm, hB.2]
      ext a b
      simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
      have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hw_pos
      push_cast
      field_simp [hwc]
      ring
    refine ⟨E, F, C, ⟨ρ, hρ, hE_psd, hE_sum⟩, ⟨ρ, hρ, hF_psd, hF_sum⟩, hC_tester, ?_, ?_⟩
    · intro j
      simp only [E, smul_smul, mul_inv_cancel₀ (ne_of_gt hw_pos), one_smul, add_sub_cancel]
    · intro k
      simp only [F, smul_smul, mul_inv_cancel₀ (ne_of_gt hw_pos), one_smul, add_sub_cancel]

private lemma mixedInput_isDensity (d₀ : ℕ) (hd₀ : 0 < d₀) :
    SedlakTesterMax.IsDensity (SedlakTesterMax.mixedInput d₀) := by
  refine ⟨?_, ?_⟩
  · exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg d₀))
  · simp only [SedlakTesterMax.mixedInput, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Complex.real_smul]
    have hd : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd₀)
    push_cast
    exact inv_mul_cancel₀ hd

private lemma kronecker_one_mixedInput (d₀ d₁ : ℕ) :
    Matrix.kronecker (1 : SedlakTesterMax.Input d₁) (SedlakTesterMax.mixedInput d₀) =
      ((d₀ : ℝ)⁻¹) • (1 : SedlakTesterMax.Effect d₀ d₁) := by
  ext ⟨i₁, i₀⟩ ⟨j₁, j₀⟩
  by_cases h1 : i₁ = j₁
  · by_cases h0 : i₀ = j₀
    · subst h1; subst h0
      simp [SedlakTesterMax.mixedInput, Matrix.kronecker, Matrix.kroneckerMap_apply]
    · subst h1
      simp [SedlakTesterMax.mixedInput, Matrix.kronecker, Matrix.kroneckerMap_apply, h0]
  · simp [SedlakTesterMax.mixedInput, Matrix.kronecker, Matrix.kroneckerMap_apply, h1]

private lemma computational_hasNormalization (d₀ d₁ : ℕ) :
    SedlakTesterMax.HasNormalization (SedlakTesterMax.computational d₀ d₁)
      (SedlakTesterMax.mixedInput d₀) := by
  refine ⟨?_, ?_⟩
  · intro k
    have hdiag : (Matrix.diagonal fun i : SedlakTesterMax.JointIndex d₀ d₁ =>
        if finProdFinEquiv i = k then (1 : ℂ) else 0).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      split_ifs <;> simp
    exact hdiag.smul (inv_nonneg.mpr (Nat.cast_nonneg d₀))
  · rw [kronecker_one_mixedInput]
    simp only [SedlakTesterMax.computational, ← Finset.smul_sum]
    congr 1
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

private lemma fourier_hasNormalization (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    SedlakTesterMax.HasNormalization (SedlakTesterMax.fourier d₀ d₁)
      (SedlakTesterMax.mixedInput d₀) := by
  set D : ℕ := d₁ * d₀
  have hD_pos : 0 < D := Nat.mul_pos hd₁ hd₀
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  refine ⟨?_, ?_⟩
  · intro k
    exact (outer_posSemidef (SedlakTesterMax.fourierVector d₀ d₁ k)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg d₀))
  · rw [kronecker_one_mixedInput]
    simp only [SedlakTesterMax.fourier, ← Finset.smul_sum]
    congr 1
    ext i j
    simp only [Matrix.sum_apply, Matrix.of_apply, SedlakTesterMax.fourierVector]
    set a : ℕ := (finProdFinEquiv i).val
    set b : ℕ := (finProdFinEquiv j).val
    have hfactor : ∀ k : Fin D,
        ((Real.sqrt (↑D : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a * k.val / (↑D : ℂ))) *
        star ((Real.sqrt (↑D : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * b * k.val / (↑D : ℂ))) =
        (D : ℂ)⁻¹ *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (b : ℂ)) / (↑D : ℂ))) ^ k.val := by
      intro k
      have hconj_exp :
          star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * b * k.val / (↑D : ℂ))) =
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * b * k.val / (↑D : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
          map_ofNat]
        ring
      have hsqrt_inv : ((Real.sqrt (↑D : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (↑D : ℝ) : ℂ)⁻¹) = (D : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
      rw [star_mul', hconj_exp, mul_mul_mul_comm, hsqrt_inv, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 2
      ring
    rw [Finset.sum_congr rfl fun k _ => hfactor k, ← Finset.mul_sum]
    set z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (b : ℂ)) / (↑D : ℂ))
    by_cases hij : i = j
    · subst hij
      have hz : z = 1 := by dsimp [z, a, b]; simp
      rw [hz, Matrix.one_apply_eq]
      simp only [one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hD_ne
    · rw [Matrix.one_apply_ne hij]
      have hab : a ≠ b := by
        intro h
        exact hij (finProdFinEquiv.injective (Fin.ext h))
      have hz_ne : z ≠ 1 := by
        intro hz1
        rw [Complex.exp_eq_one_iff] at hz1
        obtain ⟨m, hm⟩ := hz1
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h1 : ((a : ℂ) - (b : ℂ)) / (D : ℂ) = (m : ℂ) := by
          have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (((a : ℂ) - (b : ℂ)) / (D : ℂ)) =
              (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
            calc (2 * (Real.pi : ℂ) * Complex.I) * (((a : ℂ) - (b : ℂ)) / (D : ℂ))
                = 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (b : ℂ)) / (D : ℂ) := by ring
              _ = m * (2 * (Real.pi : ℂ) * Complex.I) := hm
              _ = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by ring
          exact mul_left_cancel₀ hpi h2
        have h2 : (a : ℤ) - (b : ℤ) = m * (D : ℤ) := by
          have h3 : ((a : ℂ) - (b : ℂ)) = (m : ℂ) * (D : ℂ) := (div_eq_iff hD_ne).mp h1
          exact_mod_cast h3
        have ha_lt : a < D := (finProdFinEquiv i).isLt
        have hb_lt : b < D := (finProdFinEquiv j).isLt
        have hm0 : m = 0 := by
          by_contra hmne
          rcases lt_or_gt_of_ne hmne with hmneg | hmpos
          · have : m ≤ -1 := by omega
            have : m * (D : ℤ) ≤ -(D : ℤ) := by nlinarith
            omega
          · have : 1 ≤ m := by omega
            have : (D : ℤ) ≤ m * (D : ℤ) := by nlinarith
            omega
        subst hm0
        omega
      have hzD : z ^ D = 1 := by
        rw [← Complex.exp_nat_mul]
        rw [Complex.exp_eq_one_iff]
        refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
        push_cast
        field_simp [hD_ne]
      have hgeom : ∑ k : Fin D, z ^ k.val = 0 := by
        have h1 : (z - 1) * ∑ k : Fin D, z ^ k.val = z ^ D - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k), mul_comm]
          exact geom_sum_mul z D
        rw [hzD, sub_self] at h1
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hz_ne)
      rw [hgeom, mul_zero]

private lemma lower_bound_proof (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (w : ℝ) (hw0 : 0 ≤ w)
    (hcompat : SedlakTesterMax.CompatibleAt w
      (SedlakTesterMax.computational d₀ d₁) (SedlakTesterMax.fourier d₀ d₁)) :
    SedlakTesterMax.bound d₀ d₁ ≤ w := by
  set D : ℕ := d₁ * d₀
  have hD_pos : 0 < D := Nat.mul_pos hd₁ hd₀
  have hd₀_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  obtain ⟨E, F, C, ⟨ρE, _hρE, hE⟩, ⟨ρF, _hρF, hF⟩, ⟨ρC, hρC, hC⟩, hmargA, hmargB⟩ := hcompat
  let e : Fin D → SedlakTesterMax.JointIndex d₀ d₁ → ℂ :=
    fun j i => if finProdFinEquiv i = j then 1 else 0
  have he_norm : ∀ j, vecNormSq (e j) = 1 := by
    intro j
    simp only [vecNormSq, e]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm j)]
    · rw [Equiv.apply_symm_apply]; simp
    · intro i _ hi
      have : finProdFinEquiv i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf_norm : ∀ k, vecNormSq (SedlakTesterMax.fourierVector d₀ d₁ k) = 1 := by
    intro k
    simp only [vecNormSq, SedlakTesterMax.fourierVector, Complex.normSq_mul, Complex.normSq_inv,
      Complex.normSq_ofReal]
    have hexp1 : ∀ i : SedlakTesterMax.JointIndex d₀ d₁, Complex.normSq
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (finProdFinEquiv i).val * k.val / (↑D : ℂ))) = 1 := by
      intro i
      rw [← Complex.sq_norm]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (finProdFinEquiv i).val * k.val / (↑D : ℂ) =
          (((2 * Real.pi * (finProdFinEquiv i).val * k.val / D : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hterm_f : ∀ i : SedlakTesterMax.JointIndex d₀ d₁,
        (√↑(d₁ * d₀) * √↑(d₁ * d₀))⁻¹ *
          Complex.normSq (Complex.exp (2 * ↑Real.pi * Complex.I * ↑↑(finProdFinEquiv i) * ↑↑k / ↑(d₁ * d₀))) =
        ((D : ℝ))⁻¹ := fun i => by
      rw [hexp1 i, mul_one, Real.mul_self_sqrt (Nat.cast_nonneg (d₁ * d₀))]
    rw [Finset.sum_congr rfl fun i _ => hterm_f i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hDcast : ((d₁ * d₀ : ℕ) : ℝ) = (D : ℝ) := rfl
    rw [hDcast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hD_pos))
  have hip_ef : ∀ j k, ‖ip (e j) (SedlakTesterMax.fourierVector d₀ d₁ k)‖ =
      1 / Real.sqrt (↑D : ℝ) := by
    intro j k
    have hip_eq : ip (e j) (SedlakTesterMax.fourierVector d₀ d₁ k) =
        SedlakTesterMax.fourierVector d₀ d₁ k (finProdFinEquiv.symm j) := by
      simp only [ip, dotProduct, Pi.star_apply, e]
      rw [Finset.sum_eq_single (finProdFinEquiv.symm j)]
      · rw [Equiv.apply_symm_apply]; simp
      · intro i _ hi
        have : finProdFinEquiv i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hip_eq, SedlakTesterMax.fourierVector, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (finProdFinEquiv (finProdFinEquiv.symm j)).val * k.val / (↑D : ℂ) =
        (((2 * Real.pi * (finProdFinEquiv (finProdFinEquiv.symm j)).val * k.val / D : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, one_div]
  have htrC : (∑ j : Fin D, ∑ k : Fin D, (C (j, k)).trace.re) = (d₁ : ℝ) := by
    have hsum : (∑ j : Fin D, ∑ k : Fin D, (C (j, k)).trace) = (d₁ : ℂ) := by
      rw [← Fintype.sum_prod_type (f := fun jk : Fin D × Fin D => (C jk).trace),
        ← Matrix.trace_sum, hC.2]
      unfold Matrix.kronecker
      rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, hρC.2, mul_one]
    have h1 : (∑ j : Fin D, ∑ k : Fin D, (C (j, k)).trace.re) =
        (∑ j : Fin D, ∑ k : Fin D, (C (j, k)).trace).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => (Complex.re_sum _ _).symm
    rw [h1, hsum]
    simp
  have hlowA : (d₁ : ℝ) * (1 - w) ≤
      ∑ j : Fin D, ∑ k : Fin D, (star (e j) ⬝ᵥ (C (j, k)).mulVec (e j)).re := by
    have hterm : ∀ j : Fin D, (1 - w) / (d₀ : ℝ) ≤
        ∑ k : Fin D, (star (e j) ⬝ᵥ (C (j, k)).mulVec (e j)).re := by
      intro j
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hmargA j]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, Complex.add_re]
      have hEj : 0 ≤ (w • (star (e j) ⬝ᵥ (E j).mulVec (e j))).re := by
        rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg hw0 (psd_dotProduct_re_nonneg (hE.1 j) (e j))
      have hAj : ((1 - w) • (star (e j) ⬝ᵥ (SedlakTesterMax.computational d₀ d₁ j).mulVec (e j))).re =
          (1 - w) / (d₀ : ℝ) := by
        have h1 : star (e j) ⬝ᵥ (SedlakTesterMax.computational d₀ d₁ j).mulVec (e j) =
            (((d₀ : ℝ)⁻¹ : ℝ) : ℂ) := by
          have h2 : SedlakTesterMax.computational d₀ d₁ j = ((d₀ : ℝ)⁻¹) • outer (e j) := by
            ext a b
            simp only [SedlakTesterMax.computational, outer, Matrix.smul_apply,
              Matrix.diagonal_apply, Matrix.of_apply, e]
            by_cases hab : a = b
            · subst hab; by_cases ha : finProdFinEquiv a = j <;> simp [ha]
            · have hne : ¬ (finProdFinEquiv a = j ∧ finProdFinEquiv b = j) := by
                rintro ⟨ha, hb⟩; exact hab (finProdFinEquiv.injective (ha.trans hb.symm))
              by_cases ha : finProdFinEquiv a = j
              · have hb : finProdFinEquiv b ≠ j := fun hb => hne ⟨ha, hb⟩
                simp [hab, ha, hb]
              · simp [hab, ha]
          rw [h2, Matrix.smul_mulVec, dotProduct_smul, dotProduct_outer_mulVec, ip_self,
            he_norm j, Complex.ofReal_one, Complex.normSq_one, Complex.ofReal_one,
            Complex.real_smul, mul_one]
        rw [h1, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
      linarith
    calc (d₁ : ℝ) * (1 - w) = ∑ _j : Fin D, (1 - w) / (d₀ : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hDcast : (D : ℝ) = (d₁ : ℝ) * (d₀ : ℝ) := by push_cast [D]; ring
            rw [hDcast]; field_simp [ne_of_gt hd₀_pos]
      _ ≤ ∑ j : Fin D, ∑ k : Fin D, (star (e j) ⬝ᵥ (C (j, k)).mulVec (e j)).re :=
            Finset.sum_le_sum fun j _ => hterm j
  have hlowB : (d₁ : ℝ) * (1 - w) ≤
      ∑ j : Fin D, ∑ k : Fin D,
        (star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
          (C (j, k)).mulVec (SedlakTesterMax.fourierVector d₀ d₁ k)).re := by
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin D, (1 - w) / (d₀ : ℝ) ≤
        ∑ j : Fin D, (star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
          (C (j, k)).mulVec (SedlakTesterMax.fourierVector d₀ d₁ k)).re := by
      intro k
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hmargB k]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, Complex.add_re]
      have hFk : 0 ≤ (w • (star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
          (F k).mulVec (SedlakTesterMax.fourierVector d₀ d₁ k))).re := by
        rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg hw0 (psd_dotProduct_re_nonneg (hF.1 k) _)
      have hBk : ((1 - w) • (star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
          (SedlakTesterMax.fourier d₀ d₁ k).mulVec (SedlakTesterMax.fourierVector d₀ d₁ k))).re =
          (1 - w) / (d₀ : ℝ) := by
        have h1 : star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
            (SedlakTesterMax.fourier d₀ d₁ k).mulVec (SedlakTesterMax.fourierVector d₀ d₁ k) =
            (((d₀ : ℝ)⁻¹ : ℝ) : ℂ) := by
          change star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
            (((d₀ : ℝ)⁻¹) • outer (SedlakTesterMax.fourierVector d₀ d₁ k)).mulVec
              (SedlakTesterMax.fourierVector d₀ d₁ k) = _
          rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_outer_mulVec, ip_self,
            hf_norm k, Complex.ofReal_one, Complex.normSq_one, Complex.ofReal_one,
            Complex.real_smul, mul_one]
        rw [h1, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
      linarith
    calc (d₁ : ℝ) * (1 - w) = ∑ _k : Fin D, (1 - w) / (d₀ : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hDcast : (D : ℝ) = (d₁ : ℝ) * (d₀ : ℝ) := by push_cast [D]; ring
            rw [hDcast]; field_simp [ne_of_gt hd₀_pos]
      _ ≤ ∑ k : Fin D, ∑ j : Fin D,
            (star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
              (C (j, k)).mulVec (SedlakTesterMax.fourierVector d₀ d₁ k)).re :=
            Finset.sum_le_sum fun k _ => hterm k
  have hup : ∑ j : Fin D, ∑ k : Fin D,
      ((star (e j) ⬝ᵥ (C (j, k)).mulVec (e j)).re +
        (star (SedlakTesterMax.fourierVector d₀ d₁ k) ⬝ᵥ
          (C (j, k)).mulVec (SedlakTesterMax.fourierVector d₀ d₁ k)).re) ≤
      (1 + 1 / Real.sqrt (↑D : ℝ)) * (d₁ : ℝ) := by
    rw [← htrC, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := psd_two_vector_trace_bound (hC.1 (j, k)) (e j)
      (SedlakTesterMax.fourierVector d₀ d₁ k) (he_norm j) (hf_norm k)
    rwa [hip_ef j k] at h
  have hcomb : 2 * (d₁ : ℝ) * (1 - w) ≤ (1 + 1 / Real.sqrt (↑D : ℝ)) * (d₁ : ℝ) := by
    have hadd := add_le_add hlowA hlowB
    simp_rw [← Finset.sum_add_distrib] at hadd
    linarith
  have hcancel : 2 * (1 - w) ≤ 1 + 1 / Real.sqrt (↑D : ℝ) := by
    nlinarith
  unfold SedlakTesterMax.bound
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro d₀ d₁ hd₀ hd₁
  have hb_nonneg : 0 ≤ SedlakTesterMax.bound d₀ d₁ := by
    unfold SedlakTesterMax.bound
    have h1 : (1 : ℝ) ≤ Real.sqrt (↑(d₁ * d₀) : ℝ) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Nat.mul_pos hd₁ hd₀
    have h2 : 1 / Real.sqrt (↑(d₁ * d₀) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
    linarith
  have hb_le_one : SedlakTesterMax.bound d₀ d₁ ≤ 1 := by
    unfold SedlakTesterMax.bound
    have hpos : 0 ≤ 1 / Real.sqrt (↑(d₁ * d₀) : ℝ) := by positivity
    linarith
  have hupper : ∀ (p q : ℕ), 0 < p → 0 < q →
      ∀ (A : Fin p → SedlakTesterMax.Effect d₀ d₁)
        (B : Fin q → SedlakTesterMax.Effect d₀ d₁) (ρ : SedlakTesterMax.Input d₀),
        SedlakTesterMax.IsDensity ρ →
        SedlakTesterMax.HasNormalization A ρ →
        SedlakTesterMax.HasNormalization B ρ →
        SedlakTesterMax.robustness A B ≤ SedlakTesterMax.bound d₀ d₁ := by
    intro p q hp hq A B ρ hρ hA hB
    refine csInf_le ⟨0, fun x hx => hx.1⟩ ?_
    exact ⟨hb_nonneg, hb_le_one, upper_bound_proof d₀ d₁ p q hd₀ hd₁ hp hq A B ρ hρ hA hB⟩
  refine ⟨hupper, mixedInput_isDensity d₀ hd₀, computational_hasNormalization d₀ d₁,
    fourier_hasNormalization d₀ d₁ hd₀ hd₁, ?_⟩
  have hD_pos : 0 < d₁ * d₀ := Nat.mul_pos hd₁ hd₀
  refine le_antisymm
    (hupper (d₁ * d₀) (d₁ * d₀) hD_pos hD_pos _ _ _
      (mixedInput_isDensity d₀ hd₀) (computational_hasNormalization d₀ d₁)
      (fourier_hasNormalization d₀ d₁ hd₀ hd₁)) ?_
  refine le_csInf ?_ ?_
  · exact ⟨SedlakTesterMax.bound d₀ d₁, hb_nonneg, hb_le_one,
      upper_bound_proof d₀ d₁ (d₁ * d₀) (d₁ * d₀) hd₀ hd₁ hD_pos hD_pos _ _ _
        (mixedInput_isDensity d₀ hd₀) (computational_hasNormalization d₀ d₁)
        (fourier_hasNormalization d₀ d₁ hd₀ hd₁)⟩
  · rintro w ⟨hw0, _hw1, hcompat⟩
    exact lower_bound_proof d₀ d₁ hd₀ hd₁ w hw0 hcompat
