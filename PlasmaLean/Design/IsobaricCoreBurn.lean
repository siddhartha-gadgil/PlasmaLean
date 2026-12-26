/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CausalCoreBurn
public import PlasmaLean.Design.ShapedWallPressure
public import PlasmaLean.Theory.Equilibrium.VacuumPressure
public import PlasmaLean.Theory.Equilibrium.WallVirial
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # A pressure-matched collisional launch on the original harmonic guide

A neutral, tritium-free cold wall layer has 300 times the hot reference ion density.
Its pressure matches that of D, T and two electrons at 15 keV. The four-percent
core gate subsequently excludes whole-vessel static balance even with arbitrary
positive transition pressure and a changed interior field at the same cut flux.
The incident powers below are one-way fluxes in GW/m². -/
public section
namespace PlasmaLean.Design.IsobaricCoreBurn

open Fields Vacuum MeasureTheory Set
open Equilibrium.WallVirial

/-- Both endpoint preparations give the same actual scalar pressure in pascals,
so every local convex mixture does too. -/
theorem initial_pressure (w : ℝ) :
    1.602176634e-16 * 5e19 * (w * (4 * 15) + (1 - w) * (2 * 300 * 0.1)) =
      (480652.9902 : ℝ) := by ring

/-- At launch the pressure read from the kinetic trace satisfies static force balance
on the very same vacuum field. No differentiability of the mixing function is needed. -/
theorem launch_balance {Ω : Set Space} {H : Space → Space} {μ : ℝ} (hm : 0 < μ)
    (vac : VacuumField Ω H) (w : Space → ℝ) :
    VacuumPressure.BalanceOn μ H (fun x => 1.602176634e-16 * 5e19 *
      (w x * (4 * 15) + (1 - w x) * (2 * 300 * 0.1))) Ω := by
  simp_rw [initial_pressure]
  exact VacuumPressure.constant_balanceOn_of_vacuum hm vac _

/-- Use the thermal kinetic energy defect bound for the two temperatures and the
two broad rest-mass bins. D and T may have different masses. -/
theorem startup_stocks {hD hT he cD ce : ℝ}
    (hd : hD ≤ 22.5 + 15 * 15 ^ 2 / (8 * 1800000 - 6 * 15))
    (ht : hT ≤ 22.5 + 15 * 15 ^ 2 / (8 * 1800000 - 6 * 15))
    (he' : he ≤ 22.5 + 15 * 15 ^ 2 / (8 * 510 - 6 * 15))
    (cd : cD ≤ 0.15 + 15 * 0.1 ^ 2 / (8 * 1800000 - 6 * 0.1))
    (ce' : ce ≤ 0.15 + 15 * 0.1 ^ 2 / (8 * 510 - 6 * 0.1)) :
    hD + hT + 2 * he < 91.70 ∧ 300 * (cD + ce) < 90.012 := by
  constructor <;> linarith only [hd, ht, he', cd, ce']

/-- Dilute and dense parts are mixtures in the *same* volume. Charging all cold
particles and the transition gives whole-load absorbed gain at least 3.249. -/
theorem absorbed_goal {scale hotVolume total start sustain out : ℝ} (hs : 0 < scale)
    (hot : hotVolume ≤ 0.75 ^ 2 * scale) (volume : total ≤ 1.00034 ^ 2 * scale)
    (paid : start ≤ 91.70 * hotVolume + 90.012 * (total - hotVolume))
    (pos : 0 < start) (off : sustain = 0) (fusion : 17500 * 0.04 * 0.65 ^ 2 * scale ≤ out)
    {maintained : Prop} (hm : maintained) (net : ℝ) :
    (Contract.PulseGoal.absorbedGain 3.249 (by norm_num)).Met maintained out start sustain net := by
  refine ⟨hm, pos.le, by linarith only [off], by linarith only [pos, off], ?_⟩
  linarith only [hs, paid, hot, volume, fusion, off]

/-- Pressure excess remains positive when the entire potentially depleted annulus
has zero pressure. Inside/outside constants are in pascals and volumes in m³. -/
theorem gate_excess {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → ℝ} (hp : Integrable p ν) (core inner : Set X) (hc : MeasurableSet core)
    (hi : MeasurableSet inner) (sub : core ⊆ inner) (nonneg : ∀ x, 0 ≤ p x)
    (hot : ∀ x ∈ core, 1040000 ≤ p x) (cold : ∀ x ∉ inner, p x = 480652.9902)
    {vol : ℝ} (hv : 0 < vol) (cv : ν.real core = 0.65 ^ 2 * vol)
    (iv : ν.real inner = 0.80 ^ 2 * vol) :
    131782 * vol < ∫ x, p x - 480652.9902 ∂ν := by
  let f := core.indicator (fun _ => (1040000 : ℝ))
  let g := inner.indicator (fun _ => (480652.9902 : ℝ))
  have hf : Integrable f ν := (integrable_const _).indicator hc
  have hg : Integrable g ν := (integrable_const _).indicator hi
  have h := integral_mono (hf.sub hg) (hp.sub (integrable_const _)) (fun x => by
    change f x - g x ≤ p x - 480652.9902
    by_cases hx : x ∈ core
    · simpa [f, g, hx, sub hx] using hot x hx
    · by_cases hy : x ∈ inner
      · simpa [f, g, hx, hy] using nonneg x
      · simp [f, g, hx, hy, cold x hy])
  change (∫ x, f x - g x ∂ν) ≤ ∫ x, p x - 480652.9902 ∂ν at h
  rw [integral_sub hf hg] at h
  simp only [f, g, integral_indicator_const _ hc, integral_indicator_const _ hi,
    smul_eq_mul, cv, iv] at h
  linarith only [h, hv]

/-- Equal actual wall traction and cut-flux orthogonality exclude the *actual*
gate field from static force balance. Pressure may fall below its launch value
in the transition. -/
theorem gate_not_static {X : Type*} [MeasurableSpace X] {ν : Measure X} {μ : ℝ}
    {p : X → ℝ} {B H : X → Vec3} {W : Fin 3 → Fin 3 → ℝ} (hm : 0 < μ)
    (ref : AffineBalance ν μ (fun _ => 480652.9902) H W)
    (orth : (∫ x, (B x - H x) ⬝ᵥ H x ∂ν) = 0)
    (hot : 0 < ∫ x, p x - 480652.9902 ∂ν) : ¬ AffineBalance ν μ p B W := by
  intro hb
  have h := full_orthogonal_comparison hb ref orth
  rw [sub_self, mul_zero] at h
  have nn : 0 ≤ ∫ x, squareStrength (B x - H x) ∂ν := by
    apply integral_nonneg
    intro x
    unfold squareStrength
    positivity
  have pos := mul_pos (show 0 < 6 * μ by positivity) hot
  linarith only [h, nn, pos]

/-- Relativistic half-space incidence divided by the classical Maxwellian value.
The radial denominator bounds follow by gamma moments and sqrt(1+y) ≤ 1+y/2. -/
theorem relativistic_flux_ratio {t Z : ℝ} (ht : 0 ≤ t) (small : t ≤ 0.0002)
    (lo : 1 + 1.5 * t ≤ Z) (hi : Z ≤ 1 + 1.875 * t + 0.9375 * t ^ 2) :
    0.9999 < (1 + 1.5 * t) / Z ∧ (1 + 1.5 * t) / Z ≤ 1 := by
  have hZ : 0 < Z := by linarith only [lo, ht]
  constructor
  · apply (lt_div_iff₀ hZ).mpr
    nlinarith only [hi, ht, small, mul_nonneg ht (sub_nonneg.mpr small)]
  · exact (div_le_one hZ).mpr lo

private theorem speed_test {M lo hi : ℝ} (hp : 0 < M) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (l : lo ^ 2 * (Real.pi * M) < (1.5e22 * 1.602176634e-17 * 299792458 / 1e9) ^ 2 * 0.2)
    (u : (1.5e22 * 1.602176634e-17 * 299792458 / 1e9) ^ 2 * 0.2 < hi ^ 2 * (Real.pi * M)) :
    let q := (1.5e22 * 1.602176634e-17 * 299792458 / 1e9) * Real.sqrt (0.2 / (Real.pi * M))
    lo < q ∧ q < hi := by
  dsimp only
  let A : ℝ := 1.5e22 * 1.602176634e-17 * 299792458 / 1e9
  have hp' : 0 < Real.pi * M := mul_pos Real.pi_pos hp
  have root := Real.sq_sqrt (show 0 ≤ (0.2 : ℝ) / (Real.pi * M) by positivity)
  have sq : (A * Real.sqrt (0.2 / (Real.pi * M))) ^ 2 =
      A ^ 2 * 0.2 / (Real.pi * M) := by rw [mul_pow, root, mul_div_assoc]
  have qn : 0 ≤ A * Real.sqrt (0.2 / (Real.pi * M)) := by dsimp [A]; positivity
  exact ⟨(sq_lt_sq₀ hl qn).mp (sq.trans_gt ((lt_div_iff₀ hp').mpr l)),
    (sq_lt_sq₀ qn hh).mp (sq.trans_lt ((div_lt_iff₀ hp').mpr u))⟩

/-- Check the true gross charged energy flux in GW/m² with broad laboratory rest
mass intervals in keV and the relativistic incidence factors from the radial integral. -/
theorem cold_wall_band {Me MD re rD : ℝ} (me0 : 510.9 ≤ Me) (me1 : Me ≤ 511.1)
    (md0 : 1875000 ≤ MD) (md1 : MD ≤ 1876000)
    (relE : re ∈ Icc (0.9999 : ℝ) 1) (relD : rD ∈ Icc (0.9999 : ℝ) 1) :
    let A : ℝ := 1.5e22 * 1.602176634e-17 * 299792458 / 1e9
    let Q := re * (A * Real.sqrt (0.2 / (Real.pi * Me))) +
      rD * (A * Real.sqrt (0.2 / (Real.pi * MD)))
    817 < Q ∧ Q < 818 := by
  have hb {M l u : ℝ} (hl : 0 ≤ l) (hm : l ≤ M) (hu : M ≤ u) :
      3.1415 * l ≤ Real.pi * M ∧ Real.pi * M ≤ 3.1416 * u :=
    ⟨mul_le_mul Real.pi_gt_d4.le hm hl Real.pi_pos.le,
      mul_le_mul Real.pi_lt_d4.le hu (hl.trans hm) (by norm_num)⟩
  have e := hb (by norm_num) me0 me1
  have d := hb (by norm_num) md0 md1
  have he := speed_test (M := Me) (lo := 804) (hi := 804.4) (by linarith) (by norm_num)
    (by norm_num) (by linarith only [e.2]) (by linarith only [e.1])
  have hd := speed_test (M := MD) (lo := 13.27) (hi := 13.3) (by linarith) (by norm_num)
    (by norm_num) (by linarith only [d.2]) (by linarith only [d.1])
  have prod {q r lo hi : ℝ} (h : lo < q ∧ q < hi) (hl : 0 ≤ lo)
      (hr : r ∈ Icc (0.9999 : ℝ) 1) : 0.9999 * lo ≤ r * q ∧ r * q ≤ hi :=
    ⟨mul_le_mul hr.1 h.1.le hl (by linarith only [hr.1]),
      (mul_le_mul_of_nonneg_right hr.2 (hl.trans h.1.le)).trans (by simpa using h.2.le)⟩
  have pe := prod he (by norm_num) relE
  have pd := prod hd (by norm_num) relD
  dsimp only
  constructor <;> linarith only [pe.1, pe.2, pd.1, pd.2]

/-- Test the measured cold deuteron and electron trace against the operating limit in W/m².
It suffices to count the incident power of these two species at launch. -/
theorem no_pulse_of_cold_incidence {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration}
    {Me MD re rD : ℝ} (me0 : 510.9 ≤ Me) (me1 : Me ≤ 511.1)
    (md0 : 1875000 ≤ MD) (md1 : MD ≤ 1876000)
    (relE : re ∈ Icc (0.9999 : ℝ) 1) (relD : rD ∈ Icc (0.9999 : ℝ) 1)
    (cap : (s.wallFluxLimit : ℝ) ≤ 817e9)
    (trace : let A : ℝ := 1.5e22 * 1.602176634e-17 * 299792458 / 1e9
             1e9 * (re * (A * Real.sqrt (0.2 / (Real.pi * Me))) +
               rD * (A * Real.sqrt (0.2 / (Real.pi * MD)))) ≤ h.wallHeatFlux 0) :
    ¬ Contract.FinitePulsePerformance s h := by
  have floor := (cold_wall_band me0 me1 md0 md1 relE relD).1
  dsimp only at trace floor
  apply ShapedWallPressure.no_pulse_of_initial_incident_flux (lt_of_le_of_lt cap _) le_rfl
  linarith only [trace, floor]

/-- Lowering both wall temperatures at fixed total pressure makes the cold gas
denser. A 10 MW/m² incident ceiling would force extreme thermodynamic parameters
even in the ideal classical model. Here r² is temperature divided by 0.1 keV. -/
theorem isobaric_quiet_wall {r Q n : ℝ} (hr : 0 ≤ r) (wall : 817 * r ≤ Q)
    (limit : Q ≤ 0.01) (density : n * r ^ 2 = 1.5e22) :
    0.1 * r ^ 2 < 1.5e-11 ∧ 1e32 < n := by
  have upper : r ≤ 0.01 / 817 := by linarith only [wall, limit]
  have sq := pow_le_pow_left₀ hr upper 2
  constructor
  · linarith only [sq]
  · by_contra! small
    have prod := mul_le_mul_of_nonneg_right small (sq_nonneg r)
    linarith only [sq, density, prod]

/-- Even unconstrained counterstreaming in a neutral dilute edge needs a carrier
column. Inputs are the integrated static Lorentz force and the relativistic current cap. -/
theorem dilute_layer_column {drop carriers current : ℝ} (dp : 480652 ≤ drop)
    (force : drop ≤ 5.2 * current)
    (charge : current ≤ 2 * 1.602176634e-19 * 299792458 * carriers) :
    9.62e14 < carriers := by linarith only [dp, force, charge]

end PlasmaLean.Design.IsobaricCoreBurn
