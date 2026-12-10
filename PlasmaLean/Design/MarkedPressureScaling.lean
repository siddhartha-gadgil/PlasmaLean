module

public import PlasmaLean.Design.MarkedPressureCollar
public import PlasmaLean.Design.ShapedWallSheet

/-!
# Pressure scaling and a buffered reacting core

Algebraic consequences of a tilted free-interface equilibrium and of its smooth
finite-pulse comparator. The free-boundary existence, causal continuation, and
affine virial inputs are separately identified in the companion manuscript.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MarkedPressureScaling

open Contract Fields ShapedWallSheet

/-- Each quadratic magnetic term and both signed mechanical terms of the
ideal energy scale together, for each individual admissible displacement. -/
theorem ideal_energy_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E) (v : F) (c pg jump : ℝ) :
    ‖c • u‖ ^ 2 + ‖c • v‖ ^ 2 + c ^ 2 * pg + c ^ 2 * jump =
      c ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + pg + jump) := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Transfer the actual zero-current C1 certificate to every smooth field
history agreeing with the scaled core on the marked tori. -/
theorem scaled_marked_history {T : Type*} {μ ι c : ℝ} {H : Space → Space}
    {B : T → Space → Space} {S : Set SurfaceData} (hc : 0 < c)
    (seed : EmbeddedCurrentFreeTransform μ H S 0 ι)
    (trace : ∀ t, ∀ s ∈ S, ∀ θ φ, B t (cylPoint (s.R θ φ) φ (s.z θ φ)) =
      (c • H) (cylPoint (s.R θ φ) φ (s.z θ φ)))
    (cont : ∀ t, ∀ s ∈ S, ∀ θ, ContinuousAt (B t) (s.loop θ)) (t : T) :
    EmbeddedCurrentFreeTransform μ (B t) S 0 ι :=
  MarkedPressureCollar.marked_trace
    (embeddedCurrentFreeTransform_smul_zero hc seed) (trace t) (cont t)

/-- For each reachable sufficiently small positive seed pressure choose an
admissible sheet with a linearly bounded total current. An arbitrarily small
positive dimensional current cap and a fixed dimensional pressure are compatible
after amplification at a fixed device size. The seed predicate can encode a
particular equilibrium, stable gap and displacement class. -/
theorem small_current_at_pressure {P J cap δ : ℝ} {good : ℝ → ℝ → Prop}
    (hP : 0 < P) (hJ : 0 < J) (hcap : 0 < cap) (hδ : 0 < δ)
    (seed : ∀ p, 0 < p → p < δ → ∃ I, good p I ∧ |I| ≤ J * p) :
    ∃ p I c : ℝ, good p I ∧ 0 < p ∧ 1 ≤ c ∧ c ^ 2 * p = P ∧ |c * I| < cap := by
  let L := cap ^ 2 / (J ^ 2 * P)
  have hL : 0 < L := by dsimp [L]; positivity
  let p := min (min δ P) L / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hmin : 0 < min (min δ P) L := by positivity
  have hsmall : p < min (min δ P) L := by dsimp [p]; linarith
  have hpδ := hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hpP := hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hpL : p < L := hsmall.trans_le (min_le_right _ _)
  obtain ⟨I, hgood, hI⟩ := seed p hp hpδ
  obtain ⟨hc, heq⟩ := pressureScale_spec hp hP
  let c := pressureScale p P
  change 0 < c at hc
  change c ^ 2 * p = P at heq
  have hc1 : 1 ≤ c := by
    by_contra! h
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hc) hp
    nlinarith [mul_lt_mul_of_pos_right h hp]
  have hps : J ^ 2 * P * p < cap ^ 2 := by
    convert (lt_div_iff₀ (show 0 < J ^ 2 * P by positivity)).mp hpL using 1
    ring
  have hs : (c * (J * p)) ^ 2 < cap ^ 2 := by
    calc (c * (J * p)) ^ 2 = J ^ 2 * (c ^ 2 * p) * p := by ring
      _ < cap ^ 2 := heq ▸ hps
  refine ⟨p, I, c, hgood, hp, hc1, heq, ?_⟩
  rw [abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hI hc.le).trans_lt (by nlinarith only [hs, hcap])

/-- Current suppression at fixed dimensional pressure incurs an inverse-square
magnetic storage price. Here U is the core mean energy times twice permeability. -/
theorem current_storage_floor {I B U c ℓ P : ℝ} (hc : 0 < c)
    (hP : 0 < ℓ * P) (hI : ℓ * P < |I| * B) (hU : (c * B) ^ 2 ≤ U) :
    (c * (ℓ * P)) ^ 2 < I ^ 2 * U := by
  have hsq := mul_self_lt_mul_self (mul_nonneg hc.le hP.le) (mul_lt_mul_of_pos_left hI hc)
  calc (c * (ℓ * P)) ^ 2 < (c * (|I| * B)) ^ 2 := by nlinarith only [hsq]
    _ = I ^ 2 * (c * B) ^ 2 := by simp only [mul_pow, sq_abs]; ring
    _ ≤ I ^ 2 * U := mul_le_mul_of_nonneg_left hU (sq_nonneg _)

/-- Exact quadratic density/time covariance of a coupled homogeneous rate law
on a real normed space. Its state may contain all fuel and product spectra. -/
theorem homogeneous_clock_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → E} {f : ℝ → E} {a t : ℝ}
    (h : HasDerivAt f (r (f (a * t))) (a * t))
    (hr : ∀ x, r (a • x) = a ^ 2 • r x) :
    HasDerivAt (fun s => a • f (a * s)) (r (a • f (a * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  simpa only [Function.comp_def, Pi.smul_def, hr, pow_two, ← smul_smul]
    using (h.scomp t hlin).const_smul a

/-- A common full-dilation wall traction cannot support a positive rise in
integrated pressure once it exceeds the entire reference magnetic energy of
the disturbed layer. Core magnetic energy may grow and the exterior may be
unchanged or gain energy. -/
theorem gate_virial_obstruction {rise V dp core layer ext refLayer : ℝ}
    (hpress : rise * V ≤ dp) (hcore : 0 ≤ core) (hext : 0 ≤ ext)
    (hlayer : -refLayer ≤ layer) (hlarge : refLayer < 3 * rise * V) :
    3 * dp + core + layer + ext ≠ 0 := by linarith

/-- Audited clock, charged-pressure increase and gross fusion-to-initial-thermal
ratio at the nominal pressure, allowing a one-percent startup collar. -/
theorem nominal_gate {a : ℝ} (ha : 60 / 40.3 ≤ a) :
    16 / a < 10.75 ∧ 553000 < 372000 * a ∧
    (8.5 : ℝ) * (61 * 1.01) < 0.03 * 17500 := by
  have hpos : 0 < a := by linarith
  constructor
  · apply (div_lt_iff₀ hpos).mpr
    linarith
  constructor
  · linarith
  · norm_num

/-- With measured near-five-tesla plasma trace and the nominal pressure jump,
a 5.05-tesla common trace cap is inconsistent with pressure continuity. -/
theorem nominal_trace_cap {H V μ : ℝ} (hH : 4.999 ≤ H) (hV : 0 ≤ V)
    (hμ : 1.256e-6 ≤ μ) (hjump : V ^ 2 = H ^ 2 + 2 * μ * 480652.9902) :
    5.118 < V := by
  have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 4.999) hH
  nlinarith

/-- A material surface directly receiving the narrow hot electron trace has a
large one-way flux. Inputs are the isotropic quarter-range factor, kinetic
energy above 5 keV, its speed floor, and the density fixed by the target pressure. -/
theorem direct_contact_flux {n q : ℝ} (hn : 2 * (5e19 : ℝ) * (60 / 40.3) ≤ n)
    (hq : n * (1.602176634e-16 * (15 - 5) * 4.15e7 / 4) ≤ q) : 2.46e12 < q := by
  linarith

end PlasmaLean.Design.MarkedPressureScaling
