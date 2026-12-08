import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order

open scoped BigOperators ComplexOrder

abbrev SedlakTesterMax.Input (d₀ : ℕ) := Matrix (Fin d₀) (Fin d₀) ℂ

abbrev SedlakTesterMax.JointIndex (d₀ d₁ : ℕ) := Fin d₁ × Fin d₀

abbrev SedlakTesterMax.Effect (d₀ d₁ : ℕ) :=
  Matrix (JointIndex d₀ d₁) (JointIndex d₀ d₁) ℂ

def SedlakTesterMax.IsDensity {d₀ : ℕ} (ρ : Input d₀) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def SedlakTesterMax.HasNormalization {d₀ d₁ : ℕ} {ι : Type} [Fintype ι]
    (A : ι → Effect d₀ d₁) (ρ : Input d₀) : Prop :=
  (∀ j, (A j).PosSemidef) ∧ ∑ j, A j = Matrix.kronecker (1 : Input d₁) ρ

def SedlakTesterMax.IsTester {d₀ d₁ : ℕ} {ι : Type} [Fintype ι]
    (A : ι → Effect d₀ d₁) : Prop :=
  ∃ ρ : Input d₀, IsDensity ρ ∧ HasNormalization A ρ

/-- The two mixtures, with independently chosen noise testers, are joint marginals. -/
def SedlakTesterMax.CompatibleAt {d₀ d₁ p q : ℕ} (weight : ℝ)
    (A : Fin p → Effect d₀ d₁) (B : Fin q → Effect d₀ d₁) : Prop :=
  ∃ (E : Fin p → Effect d₀ d₁) (F : Fin q → Effect d₀ d₁)
      (C : Fin p × Fin q → Effect d₀ d₁),
    IsTester E ∧ IsTester F ∧ IsTester C ∧
      (∀ j, ∑ k, C (j, k) = (1 - weight) • A j + weight • E j) ∧
      (∀ k, ∑ j, C (j, k) = (1 - weight) • B k + weight • F k)

/-- The infimum of tester noise weights in Definition 9. -/
noncomputable def SedlakTesterMax.robustness {d₀ d₁ p q : ℕ}
    (A : Fin p → Effect d₀ d₁) (B : Fin q → Effect d₀ d₁) : ℝ :=
  sInf {weight : ℝ | 0 ≤ weight ∧ weight ≤ 1 ∧ CompatibleAt weight A B}

/-- The right-hand side of (H7). -/
noncomputable def SedlakTesterMax.bound (d₀ d₁ : ℕ) : ℝ :=
  (1 - 1 / Real.sqrt (↑(d₁ * d₀) : ℝ)) / 2

noncomputable def SedlakTesterMax.mixedInput (d₀ : ℕ) : Input d₀ :=
  ((d₀ : ℝ)⁻¹) • (1 : Input d₀)

/-- Row and column indices use the same enumeration of the input-output basis. -/
noncomputable def SedlakTesterMax.computational (d₀ d₁ : ℕ)
    (k : Fin (d₁ * d₀)) : Effect d₀ d₁ :=
  ((d₀ : ℝ)⁻¹) • Matrix.diagonal (fun i : JointIndex d₀ d₁ =>
    if finProdFinEquiv i = k then (1 : ℂ) else 0)

/-- The coordinates of the Fourier basis vector in (H3). -/
noncomputable def SedlakTesterMax.fourierVector (d₀ d₁ : ℕ)
    (k : Fin (d₁ * d₀)) (i : JointIndex d₀ d₁) : ℂ :=
  ((Real.sqrt (↑(d₁ * d₀) : ℝ) : ℂ)⁻¹) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (finProdFinEquiv i).val * k.val /
      (↑(d₁ * d₀) : ℂ))

/-- The Fourier rank-one effects scaled as in (H5). -/
noncomputable def SedlakTesterMax.fourier (d₀ d₁ : ℕ)
    (k : Fin (d₁ * d₀)) : Effect d₀ d₁ :=
  ((d₀ : ℝ)⁻¹) • Matrix.of (fun i j =>
    fourierVector d₀ d₁ k i * star (fourierVector d₀ d₁ k j))

/-- The common-normalization upper bound and the specified attaining pair. -/
def wishpool_target_prop : Prop :=
  ∀ (d₀ d₁ : ℕ), 0 < d₀ → 0 < d₁ →
    (∀ (p q : ℕ), 0 < p → 0 < q →
      ∀ (A : Fin p → SedlakTesterMax.Effect d₀ d₁)
        (B : Fin q → SedlakTesterMax.Effect d₀ d₁) (ρ : SedlakTesterMax.Input d₀),
        SedlakTesterMax.IsDensity ρ →
        SedlakTesterMax.HasNormalization A ρ →
        SedlakTesterMax.HasNormalization B ρ →
        SedlakTesterMax.robustness A B ≤ SedlakTesterMax.bound d₀ d₁) ∧
    SedlakTesterMax.IsDensity (SedlakTesterMax.mixedInput d₀) ∧
    SedlakTesterMax.HasNormalization (SedlakTesterMax.computational d₀ d₁)
      (SedlakTesterMax.mixedInput d₀) ∧
    SedlakTesterMax.HasNormalization (SedlakTesterMax.fourier d₀ d₁)
      (SedlakTesterMax.mixedInput d₀) ∧
    SedlakTesterMax.robustness (SedlakTesterMax.computational d₀ d₁)
      (SedlakTesterMax.fourier d₀ d₁) = SedlakTesterMax.bound d₀ d₁
