module

public import MicroWindow.RationalMVT.RatMV
public import MicroWindow.RationalMVT.RatLG
public import MicroWindow.Main.HeadlineTheorems
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-!
# Verified Solutions Matching `Challenge.lean` Declaration-for-Declaration (`Solution.lean`)

Zero-`sorry` proofs of the three raw-Mathlib flagship analytic number theory theorems in
`Challenge.lean`, relying exclusively on standard Lean axioms (`propext`, `Quot.sound`,
`Classical.choice`).
-/

set_option autoImplicit false

attribute [-instance] instCommCStarAlgebraComplex

open scoped BigOperators ArithmeticFunction Classical
open Complex MeasureTheory Real Set Finset
open MicroWindow.RationalMVT
open MicroWindow.Main
open MicroWindow.SeamC

namespace MicroWindow.Headline

private lemma zerosIn_eq_raw (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} =
      Zeta23.zerosIn T (2 * T) := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma finsum_zeros_eq_toFinset_sum (T : ℝ) (f : ℂ → ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * f ρ) =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * f ρ := by
  rw [zerosIn_eq_raw T, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
  rfl

private lemma finsum_Ncount_eq_cast (T : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T (2 * T) : ℝ) := by
  rw [zerosIn_eq_raw T, Zeta23.Ncount,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T)),
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T)),
    Nat.cast_sum]
  rfl

private lemma finsum_filter_zeros_eq_toFinset_sum (T : ℝ) (P : ℂ → Prop) :
    (∑ᶠ ρ ∈ {ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} | P ρ},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset.filter (fun ρ => P ρ),
        (Zeta23.zeroMult ρ : ℝ) := by
  have hfin :
      ({ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} | P ρ} :
          Set ℂ).Finite := by
    refine (Zeta23.zerosIn_finite T (2 * T)).subset ?_
    intro ρ hρ
    rw [← zerosIn_eq_raw T]
    exact hρ.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp [zerosIn_eq_raw T]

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
  refine ⟨fun X₁ X₂ T c hX₁ hX₂ hT => rational_mv_mvt hX₁ hX₂ hT c, ?_⟩
  obtain ⟨C, hC, hLG⟩ := rational_lg_mvt_Ncount
  refine ⟨C, hC, fun hRH X₁ X₂ T c hX₁ hX₂ hT => ?_⟩
  dsimp only
  rw [finsum_zeros_eq_toFinset_sum T (fun ρ =>
        ‖∑ r ∈ ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2),
          c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))‖ ^ 2),
      finsum_Ncount_eq_cast T]
  exact hLG hRH X₁ X₂ T c hX₁ hX₂ hT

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
  obtain ⟨C_c, T_c, hCc, hTc, hcont⟩ := mw_theorem1_micro_window_cont hc
  obtain ⟨C_d, T_d, hCd, hTd, hdisc⟩ := mw_theorem1_micro_window_disc hc
  obtain ⟨C_j, T_j, hCj, hTj, hjhor⟩ := mw_theorem1_micro_window_Jhor hc
  set C₁ : ℝ := max (max C_c C_d) C_j
  set T₁ : ℝ := max (max T_c T_d) T_j
  refine ⟨C₁, T₁, lt_of_lt_of_le hCj (le_max_right _ _),
    hTj.trans (le_max_right _ _), fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  dsimp only
  have hT_pos : 0 < T := by linarith [hTj.trans ((le_max_right _ _).trans hT)]
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith [hTj.trans ((le_max_right _ _).trans hT)])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlog_pos) hδ_lo
  have h1 := hcont hRH (((le_max_left _ _).trans (le_max_left _ _)).trans hT) hδ_lo hδ_ub
  have h2 := hdisc hRH (((le_max_right _ _).trans (le_max_left _ _)).trans hT) hδ_lo hδ_ub
  have h3 := hjhor hRH ((le_max_right _ _).trans hT) hδ_lo hδ_ub
  refine ⟨?_, ?_, ?_⟩
  · have h1' : (1 / T) * ∫ t in T..(2 * T),
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
        C_c * δ ^ (-(1 / 4 : ℝ)) := h1
    exact h1'.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (Real.rpow_nonneg hδ_pos.le _))
  · rw [finsum_zeros_eq_toFinset_sum T (fun ρ =>
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)]
    have h2' : (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
        C_d * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := by
      simpa [M_neg_half_hor, mul_assoc] using h2
    calc _ ≤ C_d * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := h2'
      _ ≤ C₁ * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
      _ = C₁ * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := by ring
  · rw [finsum_zeros_eq_toFinset_sum T (fun ρ =>
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)]
    have h3' : δ * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
        C_j * (T * Real.log T * δ ^ (3 / 4 : ℝ)) := by
      simpa [J_neg_half_hor, M_neg_half_hor, mul_assoc] using h3
    calc _ ≤ C_j * (T * Real.log T * δ ^ (3 / 4 : ℝ)) := h3'
      _ ≤ C₁ * (T * Real.log T * δ ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C₁ * T * Real.log T * δ ^ (3 / 4 : ℝ) := by ring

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
  obtain ⟨T_c, hTc, hcont⟩ := mw_corollary2_endpoint_kappa_half_cont hc
  obtain ⟨T_d, hTd, hdisc⟩ := mw_corollary2_endpoint_kappa_half_disc hc
  refine ⟨max T_c T_d, hTc.trans (le_max_left _ _), fun {κ₀} hκ₀ hκ₀_lt => ?_⟩
  obtain ⟨C_c, hCc, hc_bd⟩ := hcont hκ₀ hκ₀_lt
  obtain ⟨C_d, hCd, hd_bd⟩ := hdisc hκ₀ hκ₀_lt
  refine ⟨max C_c C_d, lt_of_lt_of_le hCc (le_max_left _ _),
    fun hRH {T δ V} hT hδ_lo hδ_ub hV_lo hV_hi => ?_⟩
  dsimp only
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith [hTc.trans ((le_max_left _ _).trans hT)])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlog_pos) hδ_lo
  have hLδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  have henv_nn : 0 ≤ (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)) := by
    positivity
  have h1 := hc_bd hRH ((le_max_left _ _).trans hT) hδ_lo hδ_ub hV_lo hV_hi
  have h2 := hd_bd hRH ((le_max_right _ _).trans hT) hδ_lo hδ_ub hV_lo hV_hi
  refine ⟨?_, ?_⟩
  · calc _ ≤ C_c * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) := by
          simpa [P_cont, W_delta, L_delta, Set.mem_ofPred_eq, mul_assoc] using h1
      _ ≤ max C_c C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) henv_nn
      _ = max C_c C_d * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)) := by ring
  · rw [finsum_filter_zeros_eq_toFinset_sum T (fun ρ =>
        V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)),
      finsum_Ncount_eq_cast T]
    calc _ ≤ C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) := by
          simpa [P_disc, W_delta, L_delta, Set.mem_ofPred_eq, mul_assoc] using h2
      _ ≤ max C_c C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) henv_nn
      _ = max C_c C_d * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)) := by ring

end MicroWindow.Headline
