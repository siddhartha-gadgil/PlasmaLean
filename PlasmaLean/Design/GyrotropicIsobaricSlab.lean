module

public import PlasmaLean.Design.IgnitionForceBalance
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic

/-!
# A current-free pressure-matched kinetic comparison for the original guide

The planar construction uses the conserved transverse orbit centre and a finite
Fourier interpolation. The cold comparison reserves part of its phase-space
occupation for dilute parallel populations carrying the scalar pressure.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GyrotropicIsobaricSlab

open Matrix Filter Set
open scoped Topology

/-- The transverse orbit centre and the squared transverse momentum are
constant for the actual relativistic magnetic velocity, also at finite pitch. -/
theorem orbit_invariants {q B E px py : ℝ} (qb : q * B ≠ 0) (energy : E ≠ 0) :
    px / E + (-q * B * (px / E)) / (q * B) = 0 ∧
    2 * px * (q * B * (py / E)) + 2 * py * (-q * B * (px / E)) = 0 := by
  have hq : q ≠ 0 := left_ne_zero_of_mul qb
  have hB : B ≠ 0 := right_ne_zero_of_mul qb
  constructor <;> field_simp <;> ring

/-- Specular hemispherical angular integration of a ball gives a one-sided
incident power bounded by its nonrelativistic upper envelope. -/
theorem ball_power {g m R n Q : ℝ} (occ : 0 < g) (mass : 0 < m)
    (number : n = 4 * Real.pi * g * R ^ 3 / 3)
    (incidence : Q ≤ Real.pi * g * R ^ 6 / (12 * m ^ 2)) :
    Q ≤ 3 * n ^ 2 / (64 * Real.pi * g * m ^ 2) := by
  rw [number]
  convert incidence using 1
  field_simp
  ring

/-- Numerical cold-edge estimate at the stipulated density. The powers of
ten in SI give the factor 10000 for h in 1e-34 and m in 1e-31 units. -/
theorem cold_power {electron ions smoothing tails : ℝ}
    (ball : electron ≤ 3 * 1.505 ^ 2 * 6.62607015 ^ 3 * 10000 /
      (128 * 3.14 * 9.109 ^ 2)) (heavy : ions ≤ 0.001)
    (reserve : smoothing ≤ 2) (parallel : tails ≤ 1) :
    electron + ions + smoothing + tails < 597 := by
  norm_num at ball
  linarith only [ball, heavy, reserve, parallel]

/-- Both reservoirs attain the same summed scalar pressure in SI units. -/
theorem temperatures :
    let e := (1.602176634e-16 : ℝ)
    let p := (480652.9902 : ℝ)
    let cold := p / (2 * 1.505e22 * e)
    let ion := p / (1.01e20 * e) - 15.1
    0.099 < cold ∧ cold < 0.1 ∧ 14.60 < ion ∧ ion < 14.61 ∧
      2 * 1.505e22 * e * cold = p ∧ 1.01e20 * e * (15.1 + ion) = p := by
  norm_num

/-- Mix two distributions of equal number, solving exactly for the target
trace per particle by changing the fraction in the fast population. -/
theorem mixture {low target high : ℝ} (lt₁ : low < target) (lt₂ : target < high) :
    let f := (target - low) / (high - low)
    0 < f ∧ f < 1 ∧ (1 - f) * low + f * high = target := by
  dsimp only
  have d : 0 < high - low := by linarith
  refine ⟨div_pos (by linarith) d, (div_lt_one d).2 (by linarith), ?_⟩
  field_simp
  ring

/-- Two different pitch angles at the same energy and a distinct third
energy give three independent charge and pressure probes at zero wave number. -/
theorem probe_determinant {q r s u a b : ℝ} (charge : q ≠ 0)
    (pitch : r ≠ s) (energy : a ≠ b) :
    (!![q, q, q; r, s, u; a, a, b] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  change q * s * b - q * u * a - q * r * b + q * u * a + q * r * a - q * s * a ≠ 0
  convert mul_ne_zero (mul_ne_zero charge (sub_ne_zero.mpr pitch)) (sub_ne_zero.mpr energy)
    using 1; ring

/-- Solve the three moment equations exactly at all sufficiently small
wave numbers. The size of the correction goes to zero with the residual. -/
theorem cancel_mode (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ → Fin 3 → ℝ)
    (mat : ContinuousAt A 0) (res : ContinuousAt v 0) (start : v 0 = 0)
    (rank : (A 0).det ≠ 0) :
    ∃ w : ℝ → Fin 3 → ℝ, Tendsto w (𝓝 0) (𝓝 0) ∧
      ∀ᶠ k in 𝓝 0, A k *ᵥ w k + v k = 0 := by
  let w := fun k => (A k)⁻¹ *ᵥ (-v k)
  have detc : ContinuousAt (fun k => (A k).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp mat
  have cinv : ContinuousAt Ring.inverse (A 0).det := by
    have h : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [h]
    exact continuousAt_inv₀ rank
  have ai : ContinuousAt (fun k => (A k)⁻¹) 0 := (continuousAt_matrix_inv _ cinv).comp mat
  have cw : ContinuousAt w 0 := by
    dsimp only [w]
    exact ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
      (ai.prodMk res.neg))
  refine ⟨w, ?_, ?_⟩
  · simpa [w, start] using cw.tendsto
  · filter_upwards [detc.eventually_ne rank] with k hk
    simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk)]

/-- Small corrections supported strictly inside the occupied velocity set
preserve positivity and the chosen occupation ceiling on both ends. -/
theorem occupation_reserve {base correction reserve cap : ℝ}
    (lower : reserve ≤ base) (upper : base ≤ cap - reserve) (small : |correction| ≤ reserve) :
    0 ≤ base + correction ∧ base + correction ≤ cap := by
  obtain ⟨lo, hi⟩ := abs_le.mp small
  constructor <;> linarith

/-- The integrated Vlasov normal-momentum identity in the constant guide
eliminates the remaining transverse Maxwell current. -/
theorem no_transverse_current {normalDerivative B current : ℝ} (guide : B ≠ 0)
    (vlasov : normalDerivative = B * current) (flat : normalDerivative = 0) : current = 0 :=
  (mul_eq_zero.mp (vlasov.symm.trans flat)).resolve_left guide

/-- Identify the hot and cold scalar readings with the same magnetic force
integral. A strictly falling hot reading at an initially current-free launch
and a stationary cold reading exclude all sufficiently short static snapshots. -/
theorem reacting_gap {cold hot force : ℝ → ℝ} {rate : ℝ} (falls : rate < 0)
    (dc : HasDerivWithinAt cold 0 (Ici 0) 0) (dh : HasDerivWithinAt hot rate (Ici 0) 0)
    (df : HasDerivWithinAt force 0 (Ici 0) 0) (match₀ : cold 0 = hot 0) (ff : force 0 = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), force t < cold t - hot t := by
  have h := IgnitionForceBalance.path_gap dc dh df match₀ ff
    (show 0 < (0 : ℝ) - rate - 0 by linarith)
  filter_upwards [h] with t ht
  linarith only [ht]

end PlasmaLean.Design.GyrotropicIsobaricSlab
