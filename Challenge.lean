module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

public section

/-!
# Critical `k = 1/2` Negative Moments, Endpoint Large Deviations, and Rational Mean Value Theorems (`Challenge.lean`)

Three self-contained flagship analytic number theory theorems stated **directly in canonical
Mathlib primitives** (`RiemannHypothesis`, `riemannZeta`, `analyticOrderAt`,
`ArithmeticFunction.vonMangoldt`, `IsPrimePow`, `Nat.Coprime`, `MeasureTheory.integral`,
`MeasureTheory.volume`, `Finset.sum`, `finsum`) with **zero custom definitions** in the
statement surface.

## Modeling Conventions

- **Nontrivial zeros and multiplicities:** For any dyadic ordinate window `(T, 2 T]`, nontrivial
  zeros of `riemannZeta` are expressed directly as
  `zeros := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}`,
  weighted by their analytic multiplicity `(analyticOrderAt riemannZeta ρ).toNat` via `finsum`
  (`∑ᶠ`), which agrees with finite summation because the zero set in any bounded ordinate window
  is proved finite. Under `RiemannHypothesis`, every such zero satisfies `ρ.re = 1/2`, with no
  simplicity or zero-spacing assumption.
- **Horizontally shifted discrete moments vs. derivative moments:** In Declaration 2,
  `M_{-1/2}^{hor}(T; δ) = ∑_{T < γ ≤ 2T} m(ρ) ‖ζ(1/2 + δ + i γ)‖⁻¹` and
  `J_{-1/2}^{hor}(T; δ) = δ · M_{-1/2}^{hor}(T; δ)` evaluate `riemannZeta` at horizontal shifts
  `1/2 + δ + i γ` (`δ > 0`) rather than `deriv riemannZeta ρ`; these upper bounds do not by
  themselves imply a bound on Gonek's discrete derivative moment `∑ |ζ'(ρ)|⁻¹`.
- **Existential thresholds and constants:** Where a declaration asserts `∃ C` or `∃ T₁` / `∃ T₂`
  (Theorem 1.1(3), Theorem 1.2, Corollary 1.3), the statement asserts existence of a positive
  constant / finite height threshold (with the stated lower bound `100 ≤ T₁`, `100 ≤ T₂`)
  without exporting an explicit numeric formula for that threshold. By contrast, Theorem 1.1(1)
  proves the unconditional explicit constant `26` for all `X₁, X₂ ≥ 1` and `T > 0`, and
  Theorem 1.1(3) holds for all `T ≥ 10`.

## Sources

- Y. Sun, *Critical `k = 1/2` Negative Moments and Endpoint Large Deviations of `ζ(s)` Down to
  the Zero-Spacing Scale Under the Riemann Hypothesis*, Zenodo Preprint (`v1.0.0`, 9 December
  2026 UTC), `doi:10.5281/zenodo.24990953` (Version DOI `doi:10.5281/zenodo.24990954`).
- H. M. Bui, A. Florea, and A. Heycock, *Small values of the Riemann zeta-function near the
  critical line*, `arXiv:2610.27591v1` (2026).
- H. M. Bui and A. Florea, *Negative moments of the Riemann zeta-function*, *J. Reine Angew.
  Math.* (2024), no. 806, 247–288 (`doi:10.1515/crelle-2023-0091`, `arXiv:2302.07226v1`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex MeasureTheory Real Set Finset

namespace MicroWindow.Headline

/-- **Theorem 1 (Unconditional Rational Montgomery–Vaughan MVT & RH Rational Landau–Gonek MVT — Paper Theorem 1.1(1) & 1.1(3)):**
For any integers `X₁, X₂ ≥ 1`, let `R(X₁, X₂) = {(m, n) ∈ [1, X₁] × [1, X₂] : Nat.Coprime m n}`,
let `H(t) = ∑_{(m, n) ∈ R} c(m, n) (m / n)^{-i t}`, and let `C₂ = ∑_{(m, n) ∈ R} ‖c(m, n)‖²`.
1. *(Unconditional, explicit constant `26`)* For all `X₁, X₂ ≥ 1`, all `T > 0`, and all `c`:
   `|(1 / T) ∫_T^{2 T} ‖H(t)‖² dt - C₂| ≤ 26 (X₁ X₂ / T) C₂`.
2. *(Under `RiemannHypothesis`, existential absolute constant `C > 0`)* There exists an absolute
   constant `C > 0` such that under `RiemannHypothesis`, for all `X₁, X₂ ≥ 1`, all `T ≥ 10`, and
   all `c`, the multiplicity-weighted zero sum `∑_{T < γ ≤ 2 T} m(ρ) ‖H(γ)‖²` equals
   `N(T, 2 T) C₂ - (T / π) · shift` up to error at most
   `C X₁ X₂^{3/2} (log(2 X₁ X₂ T))^{5/2} C₂`. -/
theorem thm_rational_mv_and_lg_mvt :
    (∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ), 1 ≤ X₁ → 1 ≤ X₂ → 0 < T →
      let R := ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2)
      let H : ℝ → ℂ := fun t =>
        ∑ r ∈ R, c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
      let C₂ : ℝ := ∑ r ∈ R, ‖c r‖ ^ 2
      |(1 / T) * (∫ t in T..(2 * T), ‖H t‖ ^ 2) - C₂| ≤
        26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T) * C₂) ∧
    (∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 10 ≤ T →
      let R := ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2)
      let H : ℝ → ℂ := fun t =>
        ∑ r ∈ R, c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
      let C₂ : ℝ := ∑ r ∈ R, ‖c r‖ ^ 2
      let zeros : Set ℂ :=
        {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
      let Ncount : ℝ := ∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
      let shift : ℝ :=
        ∑ q ∈ (Finset.Icc 2 (X₁ * X₂)).filter IsPrimePow,
          (Λ q / Real.sqrt (q : ℝ)) *
            (∑ r₁ ∈ R, ∑ r₂ ∈ R,
              if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re
      |(∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖H ρ.im‖ ^ 2) -
        (Ncount * C₂ - (T / Real.pi) * shift)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * C₂)) := by
  sorry

/-- **Theorem 2 (RH-Only Critical `k = 1/2` Continuous & Discrete Horizontal Micro-Window Negative Moments — Paper Theorem 1.2):**
For every `c > 0`, there exist constants `C₁ > 0` and `T₁ ≥ 100` (existential in the compared
statement) such that, assuming `RiemannHypothesis` alone (with no simplicity or zero-spacing
hypotheses), uniformly for all `T ≥ T₁` and all `c / log T ≤ δ ≤ 1/2`:
1. `(1 / T) ∫_T^{2 T} ‖ζ(1/2 + δ + i t)‖⁻¹ dt ≤ C₁ δ^{-1/4}`,
2. `∑_{T < γ ≤ 2 T} m(ρ) ‖ζ(1/2 + δ + i γ)‖⁻¹ ≤ C₁ T (log T) δ^{-1/4}`,
3. `δ · ∑_{T < γ ≤ 2 T} m(ρ) ‖ζ(1/2 + δ + i γ)‖⁻¹ ≤ C₁ T (log T) δ^{3/4}`. -/
theorem thm_rh_critical_khalf_micro_window {c : ℝ} (hc : 0 < c) :
    ∃ C₁ T₁ : ℝ, 0 < C₁ ∧ (100 : ℝ) ≤ T₁ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₁ ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        ((1 / T) * ∫ t in T..(2 * T),
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
          C₁ * δ ^ (-(1 / 4 : ℝ))) ∧
        ((∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
          C₁ * T * Real.log T * δ ^ (-(1 / 4 : ℝ))) ∧
        (δ * (∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
          C₁ * T * Real.log T * δ ^ (3 / 4 : ℝ))) := by
  sorry

/-- **Theorem 3 (Closed Endpoint `κ = 1/2` Gaussian Large Deviations with `T₂(c)` Independent of `κ₀` — Paper Corollary 1.3):**
For every `c > 0`, there exists a finite height threshold `T₂ ≥ 100` (existential and strictly
**independent of `κ₀`**) such that for every `κ₀ ∈ (0, 1/2)`, there exists `C₂ > 0` such that,
assuming `RiemannHypothesis`, uniformly for all `T ≥ T₂`, all `c / log T ≤ δ ≤ 1/2`, and all
`κ₀ log(1/δ) ≤ V ≤ (1/2) log(1/δ)`:
1. Continuous Lebesgue frequency on `[T, 2 T]`:
   `(1 / T) vol({t ∈ [T, 2 T] | V < log ‖ζ(1/2 + δ + i t)‖⁻¹}) ≤ C₂ (log(1/δ))^{-1/2} exp(-V² / log(1/δ))`,
2. Multiplicity-weighted discrete zero frequency on `(T, 2 T]`:
   `(∑_{T < γ ≤ 2 T, V < log ‖ζ(1/2 + δ + i γ)‖⁻¹} m(ρ)) / N(T, 2 T) ≤ C₂ (log(1/δ))^{-1/2} exp(-V² / log(1/δ))`. -/
theorem thm_endpoint_kappa_half_large_deviations {c : ℝ} (hc : 0 < c) :
    ∃ T₂ : ℝ, (100 : ℝ) ≤ T₂ ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C₂ : ℝ, 0 < C₂ ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T₂ ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * Real.log (1 / δ) ≤ V → V ≤ (1 / 2 : ℝ) * Real.log (1 / δ) →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          let highZeros : Set ℂ :=
            {ρ ∈ zeros |
              V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)}
          ((1 / T) * (MeasureTheory.volume
              {t ∈ Set.Icc T (2 * T) |
                V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)}).toReal ≤
            C₂ * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) ∧
          ((∑ᶠ ρ ∈ highZeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) /
              (∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤
            C₂ * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)))) := by
  sorry

end MicroWindow.Headline
