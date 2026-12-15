import D5.S3.Weil.PrimeNumberTheorem.MediumPNT

open Filter Topology Asymptotics

namespace Erdos536.PrimeInputs

/-- A local, audited name for the clean medium-strength prime number
theorem supplied by `PrimeNumberTheoremAnd`. Its dependency closure uses
only Lean's standard logical principles. -/
theorem mediumPNT :
    ∃ c > 0,
      (Chebyshev.psi - id) =O[atTop]
        (fun x : ℝ ↦
          x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) :=
  MediumPNT

/-- The medium PNT error for `ψ` is smaller than every fixed real
logarithmic power. -/
theorem psi_error_isBigO_log_power (A : ℝ) :
    (Chebyshev.psi - id) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ A) := by
  obtain ⟨c, hc, hPNT⟩ := mediumPNT
  apply hPNT.trans
  have hpow : Tendsto (fun x : ℝ ↦ (Real.log x) ^ ((1 : ℝ) / 10))
      atTop atTop := by
    exact tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10) |>.comp
      Real.tendsto_log_atTop
  have hdecay :=
    (isLittleO_exp_neg_mul_rpow_atTop hc (-10 * A)).comp_tendsto hpow
  have hdecay' :
      (fun x : ℝ ↦ Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)))
        =O[atTop] (fun x : ℝ ↦ (Real.log x) ^ (-A)) := by
    apply hdecay.isBigO.congr' (Eventually.of_forall fun x ↦ rfl)
    filter_upwards [Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (0 : ℝ))] with x hx
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hx]
    congr 2
    ring
  have hmul := (isBigO_refl (fun x : ℝ ↦ x) atTop).mul hdecay'
  apply hmul.congr' (Eventually.of_forall fun x ↦ rfl)
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (0 : ℝ))] with x hx
  rw [Real.rpow_neg hx.le, div_eq_mul_inv]

/-- The elementary prime-power correction `√x log x` is smaller than the
same arbitrary fixed logarithmic PNT scale. -/
theorem sqrt_mul_log_isBigO_log_power (A : ℝ) :
    (fun x : ℝ ↦ Real.sqrt x * Real.log x) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ A) := by
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop (A + 1)
      (by norm_num : (0 : ℝ) < 1 / 2)).isBigO
  let common : ℝ → ℝ := fun x ↦ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ A
  have hmul := hlog.mul (isBigO_refl common atTop)
  apply hmul.congr'
  · filter_upwards [Real.tendsto_log_atTop.eventually
      (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℝ)]
      with x hlogx hx
    dsimp [common]
    rw [Real.sqrt_eq_rpow, Real.rpow_add hlogx]
    field_simp
    simp [Real.rpow_one]
  · filter_upwards [Real.tendsto_log_atTop.eventually
      (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℝ)]
      with x hlogx hx
    dsimp [common]
    calc
      x ^ ((1 : ℝ) / 2) *
          (x ^ ((1 : ℝ) / 2) / Real.log x ^ A) =
          (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) /
            Real.log x ^ A := by ring
      _ = x ^ ((1 : ℝ) / 2 + (1 : ℝ) / 2) /
          Real.log x ^ A := by
        rw [Real.rpow_add hx]
      _ = x / Real.log x ^ A := by
        norm_num [Real.rpow_one]

/-- Quantitative PNT for Chebyshev's `θ`, at every fixed real logarithmic
power.  This is the form needed for partial summation over primes. -/
theorem theta_error_isBigO_log_power (A : ℝ) :
    (Chebyshev.theta - id) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ A) := by
  have hraw :
      (Chebyshev.theta - Chebyshev.psi) =O[atTop]
        (fun x : ℝ ↦ Real.sqrt x * Real.log x) := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hnonneg : 0 ≤ Real.sqrt x * Real.log x :=
      mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm,
      Real.norm_of_nonneg hnonneg, mul_assoc] using
      Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
  have hdiff := hraw.trans (sqrt_mul_log_isBigO_log_power A)
  have hadd := hdiff.add (psi_error_isBigO_log_power A)
  apply hadd.congr' (Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ rfl)
  simp only [Pi.sub_apply, id_eq]
  ring

end Erdos536.PrimeInputs
