/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.ElectricBand
public import PlasmaLean.Theory.Contract.BandSpec
public import PlasmaLean.Theory.Kinetic.VacuumLittlejohnLocal

/-!
# The band form of C2 with a static electric potential (Q-38, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-38, p. 5, assessed in N-220.

The specification `BandSpec` and the magnetic `trappedReference` are unchanged: the energy and
pitch windows refer to the kinetic energy at birth. Only the orbit equation changes.

* `electricVelocity`, `EBirthOrbitOn`: the Littlejohn right-hand side with force
  `G = μ∇|B| + q∇V`; for constant `V` it is `littlejohnVelocity` (`eBirthOrbitOn_const`).
* `ElectricGCBand`, `MeetsOn`, `MeetsBandE`, `Band`: the band form with a voltage. For constant
  voltage, `Band` is equivalent to `BandContract` (`band_const_iff`).
* `ReferenceArcs`, `voltage_const_on_arc`, `ReferenceArcs.energy_eq_on_arc`: a field-line arc has
  derivative `b`, so a flux potential is constant on it and the electric energy test along the
  unperturbed well agrees with the magnetic one.
* `FluxBand`, `fluxBand_of_energy_boxes`: a domain, a flux potential, `ReferenceArcs`, and the
  band; it follows from static hypotheses only (per-birth energy boxes with a strict frontier
  inequality, compact closure in the regular phase tube, excursion bound on the box, coverage).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace PlasmaLean.Contract.Electric

open Kinetic Kinetic.GCLittlejohn Fields Vacuum

/-! ### Equations -/

/-- The electric Littlejohn right-hand side for position and parallel velocity at fixed
moment `μ`: `d Ẋ = v B* + q⁻¹ b × G`, `m d v̇ = −B*·G`. -/
def electricVelocity (B : Space → Space) (m q μ : ℝ) (V : Space → ℝ) (w : Space × ℝ) :
    Space × ℝ :=
  ((BstarPar m q B w.2 w.1)⁻¹ •
    (w.2 • Bstar m q B w.2 w.1 + q⁻¹ • cross (bhat B w.1) (forceG μ q B V w.1)),
    -m⁻¹ * (BstarPar m q B w.2 w.1)⁻¹ * ⟪Bstar m q B w.2 w.1, forceG μ q B V w.1⟫)

/-- For a constant voltage the electric right-hand side is the magnetic one. -/
theorem electricVelocity_const (B : Space → Space) (m q μ c : ℝ) :
    electricVelocity B m q μ (fun _ => c) = littlejohnVelocity B m q μ := by
  funext w
  simp only [electricVelocity, littlejohnVelocity, forceG, gradient_fun_const, smul_zero,
    add_zero, cross_smul_right, smul_smul, inner_smul_right]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [show q⁻¹ * μ = μ / q by ring]
  · dsimp only
    ring

/-- Finite-time electric orbit from a birth. -/
def EBirthOrbitOn (B : Space → Space) (m q : ℝ) (V : Space → ℝ) (b : GCBirth)
    (z : ℝ → Space × ℝ) (t : ℝ) : Prop := z 0 = (b.1, b.2.1) ∧ ∀ s ∈ Icc 0 t,
      HasDerivAt z (electricVelocity B m q b.2.2 V (z s)) s

theorem eBirthOrbitOn_const (B : Space → Space) (m q c : ℝ) :
    EBirthOrbitOn B m q (fun _ => c) = GCBirthOrbitOn B m q := by
  funext b z t
  simp only [EBirthOrbitOn, GCBirthOrbitOn, electricVelocity_const]

/-- An all-time `ElectricOrbit` restricts to a finite-time electric orbit from its birth. -/
theorem eBirthOrbitOn_of_electricOrbit {B : Space → Space} {m q μ : ℝ} {V : Space → ℝ}
    {X : ℝ → Space} {v : ℝ → ℝ} (h : ElectricOrbit m q μ B V X v) (t : ℝ) :
    EBirthOrbitOn B m q V (X 0, v 0, μ) (fun s => (X s, v s)) t :=
  ⟨rfl, fun s _ => (h.hX s).prodMk (h.hv s)⟩

/-- The total energy on phase space at fixed moment. -/
def phaseEnergy (B : Space → Space) (m q μ : ℝ) (V : Space → ℝ) (w : Space × ℝ) : ℝ :=
  energyE m q μ B V w.1 w.2

/-- **Pointwise energy conservation**: along any curve solving the electric equations at time
`t`, `K + qV` is stationary at `t`. -/
theorem phaseEnergy_stationary {B : Space → Space} {m q μ : ℝ} {V : Space → ℝ}
    {α : ℝ → Space × ℝ} {t : ℝ} (hm : m ≠ 0)
    (hα : HasDerivAt α (electricVelocity B m q μ V (α t)) t)
    (hB : DifferentiableAt ℝ (fun y => ‖B y‖) (α t).1) (hV : DifferentiableAt ℝ V (α t).1) :
    HasDerivAt (fun s => phaseEnergy B m q μ V (α s)) 0 t := by
  set X := (α t).1
  set v := (α t).2
  set Xd := (BstarPar m q B v X)⁻¹ • (v • Bstar m q B v X + q⁻¹ • cross (bhat B X)
    (forceG μ q B V X))
  have hX : HasDerivAt (fun s => (α s).1) Xd t := hα.fst
  have hv : HasDerivAt (fun s => (α s).2)
      (-m⁻¹ * (BstarPar m q B v X)⁻¹ * ⟪Bstar m q B v X, forceG μ q B V X⟫) t := hα.snd
  have hn : HasDerivAt (fun s => ‖B (α s).1‖) ⟪gradAbsB B X, Xd⟫ t := by
    have h := (hB.hasGradientAt.hasFDerivAt).comp_hasDerivAt t hX
    simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at h
    exact h
  have hVd : HasDerivAt (fun s => V (α s).1) ⟪gradient V X, Xd⟫ t := by
    have h := (hV.hasGradientAt.hasFDerivAt).comp_hasDerivAt t hX
    simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at h
    exact h
  have hH := (((hv.pow 2).const_mul m |>.div_const 2).add (hn.const_mul μ)).add
    (hVd.const_mul q)
  convert hH using 1
  · funext s; simp [phaseEnergy, energyE]
  have key : μ * ⟪gradAbsB B X, Xd⟫ + q * ⟪gradient V X, Xd⟫ = ⟪forceG μ q B V X, Xd⟫ := by
    simp only [forceG, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hc : ⟪forceG μ q B V X, Xd⟫ = (BstarPar m q B v X)⁻¹ *
      (v * ⟪Bstar m q B v X, forceG μ q B V X⟫) := by
    simp only [Xd, inner_smul_right, inner_add_right, Kinetic.inner_cross_self', mul_zero,
      add_zero, real_inner_comm (forceG μ q B V X)]
  rw [add_assoc, key, hc]
  field_simp
  push_cast
  ring

/-! ### The regular phase tube -/

/-- Phase points over `Ω` with `B ≠ 0` and `d = b · B* ≠ 0`. -/
def tube (B : Space → Space) (m q : ℝ) (Ω : Set Space) : Set (Space × ℝ) :=
  {w | w.1 ∈ Ω ∧ B w.1 ≠ 0 ∧ BstarPar m q B w.2 w.1 ≠ 0}

section Regularity

variable {B : Space → Space} {V : Space → ℝ} {Ω : Set Space} {m q μ : ℝ}

private theorem regularity (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ 2 B Ω) :
    let R := {x | x ∈ Ω ∧ B x ≠ 0}
    IsOpen R ∧ ContDiffOn ℝ 2 (fun x => ‖B x‖) R ∧ ContDiffOn ℝ 2 (bhat B) R ∧
      ContDiffOn ℝ 1 (curlb B) R ∧ ContDiffOn ℝ 1 (gradAbsB B) R := by
  intro R
  have op : IsOpen R := hB.continuousOn.isOpen_inter_preimage hΩ isOpen_compl_singleton
  have field : ContDiffOn ℝ 2 B R := hB.mono fun _ hx => hx.1
  have strength : ContDiffOn ℝ 2 (fun x => ‖B x‖) R := field.norm ℝ fun _ hx => hx.2
  have unit : ContDiffOn ℝ 2 (bhat B) R :=
    (strength.inv fun _ hx => norm_ne_zero_iff.mpr hx.2).smul field
  refine ⟨op, strength, unit, ?_, ?_⟩
  · exact curlCLM.contDiff.comp_contDiffOn (unit.fderiv_of_isOpen op (by norm_num))
  · exact (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (strength.fderiv_of_isOpen op (by norm_num))

/-- `d` as a function on phase space is continuous over the nonzero region. -/
private theorem parallel_contDiffAt (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ 2 B Ω) {w : Space × ℝ}
    (hw : w.1 ∈ Ω) (hw0 : B w.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun y : Space × ℝ => Bstar m q B y.2 y.1) w ∧
      ContDiffAt ℝ 1 (fun y : Space × ℝ => BstarPar m q B y.2 y.1) w ∧
      ContDiffAt ℝ 1 (fun y : Space × ℝ => bhat B y.1) w := by
  obtain ⟨op, -, unit, rotation, -⟩ := regularity hΩ hB
  have nh : {x | x ∈ Ω ∧ B x ≠ 0} ∈ 𝓝 w.1 := op.mem_nhds ⟨hw, hw0⟩
  have eval {f : Space → Space} (hd : ContDiffOn ℝ 1 f {x | x ∈ Ω ∧ B x ≠ 0}) :
      ContDiffAt ℝ 1 (fun y : Space × ℝ => f y.1) w := (hd.contDiffAt nh).comp w contDiffAt_fst
  have field0 : ContDiffOn ℝ 2 B {x | x ∈ Ω ∧ B x ≠ 0} := hB.mono fun _ hx => hx.1
  have field : ContDiffOn ℝ 1 B {x | x ∈ Ω ∧ B x ≠ 0} := field0.of_le (by norm_num)
  have star : ContDiffAt ℝ 1 (fun y : Space × ℝ => Bstar m q B y.2 y.1) w :=
    (eval field).add (((contDiffAt_const.mul contDiffAt_snd).div_const q).smul (eval rotation))
  exact ⟨star, (eval (unit.of_le (by norm_num))).inner ℝ star, eval (unit.of_le (by norm_num))⟩

/-- The regular phase tube is open. -/
theorem isOpen_tube (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ 2 B Ω) : IsOpen (tube B m q Ω) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hc := (parallel_contDiffAt (m := m) (q := q) hΩ hB hw.1 hw.2.1).2.1.continuousAt
  have h1 : {y : Space × ℝ | y.1 ∈ Ω ∧ B y.1 ≠ 0} ∈ 𝓝 w :=
    continuousAt_fst.preimage_mem_nhds ((regularity hΩ hB).1.mem_nhds ⟨hw.1, hw.2.1⟩)
  filter_upwards [h1, hc.eventually_ne hw.2.2] with y hy hy'
  exact ⟨hy.1, hy.2, hy'⟩

/-- **The velocity field is `C¹` on the regular phase tube** when `B` and `V` are `C²`. -/
theorem electricVelocity_smooth (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ 2 B Ω)
    (hV : ContDiffOn ℝ 2 V Ω) :
    ContDiffOn ℝ 1 (electricVelocity B m q μ V) (tube B m q Ω) := by
  obtain ⟨op, -, -, -, grad⟩ := regularity hΩ hB
  have gV : ContDiffOn ℝ 1 (gradient V) Ω :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hV.fderiv_of_isOpen hΩ (by norm_num))
  intro w hw
  obtain ⟨star, norm, unit⟩ := parallel_contDiffAt (m := m) (q := q) hΩ hB hw.1 hw.2.1
  have nh : {x | x ∈ Ω ∧ B x ≠ 0} ∈ 𝓝 w.1 := op.mem_nhds ⟨hw.1, hw.2.1⟩
  have force : ContDiffAt ℝ 1 (fun y : Space × ℝ => forceG μ q B V y.1) w := by
    have g1 := (grad.contDiffAt nh).comp w contDiffAt_fst
    have g2 := ((gV.contDiffAt (hΩ.mem_nhds hw.1))).comp w contDiffAt_fst
    exact ((contDiffAt_const (c := μ)).smul g1).add ((contDiffAt_const (c := q)).smul g2)
  have crossB := contDiff_cross.contDiffAt.comp w (unit.prodMk force)
  have den : BstarPar m q B w.2 w.1 ≠ 0 := hw.2.2
  have scale : ContDiffAt ℝ 1 (fun _ : Space × ℝ => q⁻¹) w := contDiffAt_const
  have accel : ContDiffAt ℝ 1 (fun _ : Space × ℝ => -m⁻¹) w := contDiffAt_const
  exact (((norm.inv den).smul ((contDiffAt_snd.smul star).add
    (scale.smul crossB))).prodMk
      ((accel.mul (norm.inv den)).mul (star.inner ℝ force))).contDiffWithinAt

/-- The total energy is continuous on the regular tube. -/
theorem phaseEnergy_continuousOn (hB : ContDiffOn ℝ 2 B Ω)
    (hV : ContDiffOn ℝ 2 V Ω) : ContinuousOn (phaseEnergy B m q μ V) (tube B m q Ω) := by
  have h1 : ContinuousOn (fun w : Space × ℝ => ‖B w.1‖) (tube B m q Ω) :=
    (hB.continuousOn.norm).comp continuous_fst.continuousOn fun _ hw => hw.1
  have h2 : ContinuousOn (fun w : Space × ℝ => V w.1) (tube B m q Ω) :=
    hV.continuousOn.comp continuous_fst.continuousOn fun _ hw => hw.1
  have h3 : ContinuousOn (fun w : Space × ℝ => w.2) (tube B m q Ω) := continuous_snd.continuousOn
  exact (((continuousOn_const.mul (h3.pow 2)).div_const 2).add (continuousOn_const.mul h1)).add
    (continuousOn_const.mul h2)

/-- Energy is stationary along solutions while they are in the regular tube. -/
theorem phaseEnergy_stationary_of_tube (hm : m ≠ 0) (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ 2 B Ω)
    (hV : ContDiffOn ℝ 2 V Ω) {α : ℝ → Space × ℝ} {t : ℝ}
    (hα : HasDerivAt α (electricVelocity B m q μ V (α t)) t) (ht : α t ∈ tube B m q Ω) :
    HasDerivAt (fun s => phaseEnergy B m q μ V (α s)) 0 t := by
  obtain ⟨op, strength, -⟩ := regularity hΩ hB
  refine phaseEnergy_stationary hm hα ?_ ?_
  · exact (strength.contDiffAt (op.mem_nhds ⟨ht.1, ht.2.1⟩)).differentiableAt (by norm_num)
  · exact (hV.contDiffAt (hΩ.mem_nhds ht.1)).differentiableAt (by norm_num)

end Regularity

/-! ### The band with a voltage -/

/-- `GuidingCentreBand` with the electric orbit equation. The reference population is the
magnetic `trappedReference`, whose windows refer to the kinetic energy at birth. -/
structure ElectricGCBand (B : Space → Space) (V : Space → ℝ) (m q : ℝ) (axis : Set Space)
    (ν : Measure GCBirth) (support covered : Set GCBirth) (energy pitch : Set ℝ)
    (fraction excursion horizon : ℝ) : Prop where
  mass_pos : 0 < m
  charge_ne : q ≠ 0
  axis_nonempty : axis.Nonempty
  axis_compact : IsCompact axis
  horizon_pos : 0 < horizon
  excursion_nonneg : 0 ≤ excursion
  coverage : BirthCoverage ν (trappedReference B m support energy pitch) covered fraction
  exists_orbit : ∀ b ∈ covered, ∃ z, EBirthOrbitOn B m q V b z horizon
  controls : ∀ b ∈ covered, ∀ t ∈ Icc 0 horizon, ∀ z, EBirthOrbitOn B m q V b z t →
    B (z t).1 ≠ 0 ∧ BstarPar m q B (z t).2 (z t).1 ≠ 0 ∧
      |Metric.infDist (z t).1 axis - Metric.infDist b.1 axis| ≤ excursion

theorem electricGCBand_const_iff {B : Space → Space} {c m q : ℝ} {axis : Set Space}
    {ν : Measure GCBirth} {support covered : Set GCBirth} {energy pitch : Set ℝ}
    {f d T : ℝ} :
    ElectricGCBand B (fun _ => c) m q axis ν support covered energy pitch f d T ↔
      GuidingCentreBand B m q axis ν support covered energy pitch f d T := by
  constructor
  · intro h
    exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, by simpa [eBirthOrbitOn_const] using h.8,
      by simpa [eBirthOrbitOn_const] using h.9⟩
  · intro h
    exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, by simpa [eBirthOrbitOn_const] using h.8,
      by simpa [eBirthOrbitOn_const] using h.9⟩

/-- The claim of the band form on a given domain `Ω`, with covered births and fraction: `C²`
field and potential, `div B = 0`, the electric band, and every partial orbit stays in `Ω`. -/
def MeetsOn (s : BandSpec) (B : Space → Space) (V : Space → ℝ) (Ω : Set Space)
    (covered : Set GCBirth) (fraction : ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 B Ω ∧ ContDiffOn ℝ 2 V Ω ∧ (∀ x ∈ Ω, fieldDiv B x = 0) ∧
    s.minFraction ≤ fraction ∧
    ElectricGCBand B V s.m s.q (range s.axis) s.ν s.support covered s.energy s.pitch fraction
      s.excursion s.horizon ∧
    ∀ b ∈ covered, ∀ t ∈ Icc 0 s.horizon, ∀ z, EBirthOrbitOn B s.m s.q V b z t → (z t).1 ∈ Ω

/-- The claim, quantified over the domain. -/
def MeetsBandE (s : BandSpec) (B : Space → Space) (V : Space → ℝ) : Prop :=
  ∃ (Ω : Set Space) (covered : Set GCBirth) (fraction : ℝ), MeetsOn s B V Ω covered fraction

/-- The band form of C2 with a static voltage. -/
def Band (s : BandSpec) (B : Space → Space) (V : Space → ℝ) : Prop :=
  s.Admissible ∧ MeetsBandE s B V

/-- **For constant voltage the electric band is the existing `BandContract`.** -/
theorem band_const_iff {s : BandSpec} {B : Space → Space} (c : ℝ) :
    Band s B (fun _ => c) ↔ BandContract s B := by
  unfold Band BandContract MeetsBandE MeetsBand MeetsOn
  simp only [electricGCBand_const_iff, eBirthOrbitOn_const, contDiffOn_const, true_and]

/-- Births with at least one violating partial orbit have mass at most `1 − minFraction` times
the reference mass. -/
theorem MeetsBandE.radial_loss_le {s : BandSpec} {B : Space → Space} {V : Space → ℝ}
    (h : MeetsBandE s B V) :
    s.ν.real {b ∈ s.reference B | ∃ t ∈ Icc 0 s.horizon, ∃ z, EBirthOrbitOn B s.m s.q V b z t ∧
      s.excursion < |Metric.infDist (z t).1 (range s.axis) - Metric.infDist b.1 (range s.axis)|}
      ≤ (1 - s.minFraction) * s.ν.real (s.reference B) := by
  obtain ⟨_, covered, f, _, _, _, _, hf, hband, _⟩ := h
  have hle : s.ν.real {b ∈ s.reference B | ∃ t ∈ Icc 0 s.horizon, ∃ z,
      EBirthOrbitOn B s.m s.q V b z t ∧ s.excursion <
        |Metric.infDist (z t).1 (range s.axis) - Metric.infDist b.1 (range s.axis)|}
      ≤ (1 - f) * s.ν.real (s.reference B) := by
    apply hband.coverage.loss_le
    · intro b hb
      exact hb.1
    apply Set.disjoint_left.mpr
    rintro b ⟨_, t, ht, z, hz, hfail⟩ hb
    exact hfail.not_ge (hband.controls b hb t ht z hz).2.2
  have hnn : 0 ≤ s.ν.real (s.reference B) := measureReal_nonneg
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hnn)

/-! ### Reference arcs and flux potentials -/

/-- Every reference birth has a regular well arc (a witness of `RegularMirrorBirth`) lying in
the domain `Ω`. -/
def ReferenceArcs (s : BandSpec) (B : Space → Space) (Ω : Set Space) : Prop :=
  ∀ b ∈ s.reference B, ∃ (line : ℝ → Space) (a a' : ℝ), a < a' ∧ 0 ∈ Icc a a' ∧
    line 0 = b.1 ∧
    (∀ r ∈ Icc a a', B (line r) ≠ 0 ∧ HasDerivAt line (bhat B (line r)) r ∧ line r ∈ Ω) ∧
    ‖B (line a)‖ = hamiltonian s.m b.2.2 B b.1 b.2.1 / b.2.2 ∧
    ‖B (line a')‖ = hamiltonian s.m b.2.2 B b.1 b.2.1 / b.2.2 ∧
    (∀ r ∈ Ioo a a', ‖B (line r)‖ < hamiltonian s.m b.2.2 B b.1 b.2.1 / b.2.2) ∧
    (deriv (fun r => ‖B (line r)‖) a < 0 ∧ 0 < deriv (fun r => ‖B (line r)‖) a')

/-- **A flux label is constant along a field-line arc.** The arc parametrized by arclength has
derivative `b`, and `∇ψ · B = 0` makes the derivative of `ψ` vanish. -/
theorem voltage_const_on_arc {B : Space → Space} {ψ : Space → ℝ} {line : ℝ → Space}
    {a a' : ℝ} (harc : ∀ s ∈ Icc a a', HasDerivAt line (bhat B (line s)) s)
    (hψ : ∀ s ∈ Icc a a', DifferentiableAt ℝ ψ (line s))
    (hflux : ∀ s ∈ Icc a a', ⟪gradient ψ (line s), B (line s)⟫ = 0) :
    ∀ s ∈ Icc a a', ψ (line s) = ψ (line a) := by
  have hd : ∀ s ∈ Icc a a', HasDerivAt (fun r => ψ (line r)) 0 s := by
    intro s hs
    have h := ((hψ s hs).hasGradientAt.hasFDerivAt).comp_hasDerivAt s (harc s hs)
    rw [InnerProductSpace.toDual_apply_apply, bhat, inner_smul_right, hflux s hs,
      mul_zero] at h
    exact h
  exact constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)

/-- **The voltage is constant along the reference arcs**, so the electric energy along the
unperturbed well differs from the magnetic Hamiltonian by the birth constant `qV(b)`: turning
points, transit speed and bounce action at fixed kinetic birth data agree with the magnetic
test. -/
theorem ReferenceArcs.energy_eq_on_arc {s : BandSpec} {B : Space → Space} {Ω : Set Space}
    (h : ReferenceArcs s B Ω) {Φ : ℝ → ℝ} {ψ : Space → ℝ}
    (hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x) (hflux : ∀ x ∈ Ω, ⟪gradient ψ x, B x⟫ = 0)
    {b : GCBirth} (hb : b ∈ s.reference B) :
    ∃ (line : ℝ → Space) (a a' : ℝ), 0 ∈ Icc a a' ∧ line 0 = b.1 ∧
      ∀ r ∈ Icc a a', ∀ v : ℝ, energyE s.m s.q b.2.2 B (fun x => Φ (ψ x)) (line r) v =
        hamiltonian s.m b.2.2 B (line r) v + s.q * Φ (ψ b.1) := by
  obtain ⟨line, a, a', -, h0, hl0, harc, -⟩ := h b hb
  have hc := voltage_const_on_arc (fun r hr => (harc r hr).2.1)
    (fun r hr => hψ _ (harc r hr).2.2) (fun r hr => hflux _ (harc r hr).2.2)
  refine ⟨line, a, a', h0, hl0, fun r hr v => ?_⟩
  rw [energyE, hamiltonian, hc r hr, ← hl0, hc 0 h0]

/-- **The flux band**: a domain, a flux potential `V = Φ ∘ ψ` with `∇ψ · B = 0` there, the
reference arcs in the domain, and the electric band on it. -/
def FluxBand (s : BandSpec) (B : Space → Space) (Φ : ℝ → ℝ) (ψ : Space → ℝ) : Prop :=
  s.Admissible ∧ ∃ (Ω : Set Space) (covered : Set GCBirth) (fraction : ℝ),
    ReferenceArcs s B Ω ∧ ContDiff ℝ 2 Φ ∧ ContDiffOn ℝ 2 ψ Ω ∧
      (∀ x ∈ Ω, ⟪gradient ψ x, B x⟫ = 0) ∧ MeetsOn s B (fun x => Φ (ψ x)) Ω covered fraction

theorem FluxBand.band {s : BandSpec} {B : Space → Space} {Φ : ℝ → ℝ} {ψ : Space → ℝ}
    (h : FluxBand s B Φ ψ) : Band s B (fun x => Φ (ψ x)) := by
  obtain ⟨ha, Ω, covered, f, -, -, -, -, hm⟩ := h
  exact ⟨ha, Ω, covered, f, hm⟩

/-! ### Closing existence and confinement by static energy boxes -/

/-- **`fluxBand_of_energy_boxes`.** Static hypotheses only. For each covered birth `b`, a
bounded open phase box `W` containing `(x, v)` at birth, with compact closure in the regular
phase tube, the allowed excursion throughout `W`, and a strict energy barrier
`H(birth) ≤ e < H(w)` on the frontier of `W`, where `H = K + qV`. Then every covered birth has an
orbit to the horizon and every partial orbit stays in `W`, so the flux band holds. -/
theorem fluxBand_of_energy_boxes {s : BandSpec} {B : Space → Space} {Φ : ℝ → ℝ}
    {ψ : Space → ℝ} {Ω : Set Space} {covered : Set GCBirth} {fraction : ℝ}
    (hs : s.Admissible) (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ 2 B Ω)
    (hdiv : ∀ x ∈ Ω, fieldDiv B x = 0) (hΦ : ContDiff ℝ 2 Φ) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hflux : ∀ x ∈ Ω, ⟪gradient ψ x, B x⟫ = 0) (arcs : ReferenceArcs s B Ω)
    (hfrac : s.minFraction ≤ fraction)
    (coverage : BirthCoverage s.ν (s.reference B) covered fraction)
    (boxes : ∀ b ∈ covered, ∃ (W : Set (Space × ℝ)) (e : ℝ), IsOpen W ∧
      IsCompact (closure W) ∧ closure W ⊆ tube B s.m s.q Ω ∧ (b.1, b.2.1) ∈ W ∧
      phaseEnergy B s.m s.q b.2.2 (fun x => Φ (ψ x)) (b.1, b.2.1) ≤ e ∧
      (∀ w ∈ frontier W, e < phaseEnergy B s.m s.q b.2.2 (fun x => Φ (ψ x)) w) ∧
      ∀ w ∈ W, |Metric.infDist w.1 (range s.axis) - Metric.infDist b.1 (range s.axis)| ≤
        s.excursion) :
    FluxBand s B Φ ψ := by
  set V : Space → ℝ := fun x => Φ (ψ x)
  have hV : ContDiffOn ℝ 2 V Ω := hΦ.comp_contDiffOn hψ
  have hm : s.m ≠ 0 := hs.mass_pos.ne'
  -- Per covered birth: the global orbit, and every forward partial orbit stays in the box.
  have key : ∀ b ∈ covered, ∃ W : Set (Space × ℝ), W ⊆ tube B s.m s.q Ω ∧
      (∃ z, EBirthOrbitOn B s.m s.q V b z s.horizon) ∧
      (∀ t, ∀ z, EBirthOrbitOn B s.m s.q V b z t → ∀ r ∈ Icc 0 t, z r ∈ W) ∧
      ∀ w ∈ W, |Metric.infDist w.1 (range s.axis) - Metric.infDist b.1 (range s.axis)| ≤
        s.excursion := by
    intro b hb
    obtain ⟨W, e, hW, hWc, hWU, hbW, hbe, front, hexc⟩ := boxes b hb
    have hsub : W ⊆ tube B s.m s.q Ω := subset_closure.trans hWU
    have hH : ContinuousOn (phaseEnergy B s.m s.q b.2.2 V) (closure W) :=
      (phaseEnergy_continuousOn hB hV).mono hWU
    have cons : ∀ (α : ℝ → Space × ℝ) (t : ℝ),
        HasDerivAt α (electricVelocity B s.m s.q b.2.2 V (α t)) t → α t ∈ W →
          HasDerivAt (fun r => phaseEnergy B s.m s.q b.2.2 V (α r)) 0 t :=
      fun α t hα hw => phaseEnergy_stationary_of_tube hm hΩ hB hV hα (hsub hw)
    obtain ⟨⟨γ, hγ0, hγ⟩, -⟩ := exists_global_of_energy_box (isOpen_tube hΩ hB)
      (electricVelocity_smooth hΩ hB hV) hW hWc hWU front hH cons hbW hbe
    refine ⟨W, hsub, ⟨γ, hγ0, fun r _ => (hγ r).1⟩, ?_, hexc⟩
    intro t z hz r hr
    have hz0 : z 0 = (b.1, b.2.1) := hz.1
    exact stays_in_forward hW front hH
      (fun r hr => (hz.2 r hr).continuousAt.continuousWithinAt)
      (fun r hr hw => cons z r (hz.2 r hr) hw) (hz0 ▸ hbW) (hz0 ▸ hbe) r hr
  refine ⟨hs, Ω, covered, fraction, arcs, hΦ, hψ, hflux, hΩ, hB, hV, hdiv, hfrac, ?_, ?_⟩
  · refine ⟨hs.mass_pos, hs.charge_ne, hs.axis_nonempty, hs.axis_compact, hs.horizon_pos,
      hs.excursion_nonneg, coverage, fun b hb => by obtain ⟨W, -, he, -⟩ := key b hb; exact he, ?_⟩
    intro b hb t ht z hz
    obtain ⟨W, hsub, -, hstay, hexc⟩ := key b hb
    have hw := hstay t z hz t ⟨ht.1, le_rfl⟩
    exact ⟨(hsub hw).2.1, (hsub hw).2.2, hexc _ hw⟩
  · intro b hb t ht z hz
    obtain ⟨W, hsub, -, hstay, -⟩ := key b hb
    exact (hsub (hstay t z hz t ⟨ht.1, le_rfl⟩)).1

end PlasmaLean.Contract.Electric
