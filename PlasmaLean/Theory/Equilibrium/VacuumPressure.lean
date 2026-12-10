/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Kernel.Equilibrium
public import PlasmaLean.Theory.Contract.StellaratorContract
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalar pressure on a fixed vacuum field and across an analytic vacuum collar

The current comes from the actual spatial derivative of the magnetic field, and the pressure
gradient from the scalar pressure function. On a connected open vacuum region, static force
balance makes the pressure constant. A globally real-analytic field whose current vanishes on
an open patch has the same obstruction throughout the connected region. Constant positive
pressure satisfies the interior equations; a separate boundary law can fix its value.
-/

public section
noncomputable section

namespace PlasmaLean.VacuumPressure

open Fields Vacuum Contract Set Filter
open scoped Topology

variable {Ω C : Set Space} {B : Space → Space} {p : Space → ℝ} {μ : ℝ} {x y z : Space}

/-- Static scalar pressure with positive permeability and Ampère current derived from `B`. -/
structure BalanceOn (μ : ℝ) (B : Space → Space) (p : Space → ℝ) (Ω : Set Space) : Prop where
  /-- Physical magnetic permeability. -/
  permeability_pos : 0 < μ
  /-- The Lorentz force gives the derivative of the supplied scalar pressure. -/
  hasGradientAt : ∀ x ∈ Ω, HasGradientAt p (cross (ampereCurrent μ B x) (B x)) x

/-- The spatial balance gives the kernel force law on the actual field, current and gradient. -/
theorem BalanceOn.forceBalance (h : BalanceOn μ B p Ω) (hx : x ∈ Ω) :
    ForceBalance (WithLp.ofLp (B x)) (WithLp.ofLp (ampereCurrent μ B x))
      (WithLp.ofLp (gradient p x)) :=
  ⟨congrArg WithLp.ofLp (h.hasGradientAt x hx).gradient.symm⟩

/-- At a current-free point, the actual Fréchet derivative of the pressure is zero. -/
theorem BalanceOn.hasFDerivAt_zero_of_current_eq_zero (h : BalanceOn μ B p Ω)
    (hx : x ∈ Ω) (hj : ampereCurrent μ B x = 0) :
    HasFDerivAt p (0 : Space →L[ℝ] ℝ) x := by
  have hz : HasGradientAt p (0 : Space) x := by
    simpa only [hj, ← crossBilinear_apply, map_zero, zero_apply] using h.hasGradientAt x hx
  simpa only [map_zero] using hz.hasFDerivAt

/-- Vanishing current forces equal pressures at any two interior points of a connected region. -/
theorem BalanceOn.pressure_eq_of_current_zero (h : BalanceOn μ B p Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hj : EqOn (ampereCurrent μ B) 0 Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    p x = p y := by
  exact ho.is_const_of_fderiv_eq_zero hc
    (fun a ha => (h.hasGradientAt a ha).differentiableAt.differentiableWithinAt)
    (fun _ ha => (h.hasFDerivAt_zero_of_current_eq_zero ha (hj ha)).fderiv) hx hy

/-- In particular a prescribed vacuum magnetic field admits no scalar pressure difference. -/
theorem BalanceOn.pressure_eq_of_vacuum (h : BalanceOn μ B p Ω) (hB : VacuumField Ω B)
    (hc : IsPreconnected Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) : p x = p y :=
  h.pressure_eq_of_current_zero hB.isOpen hc
    (fun _ ha => ampereCurrent_eq_zero_of_vacuum hB ha μ) hx hy

/-- Two unequal interior pressure values exclude a scalar-pressure equilibrium for the fixed
vacuum field, with no analyticity assumption. -/
theorem not_balanceOn_of_vacuum_of_ne (hB : VacuumField Ω B) (hc : IsPreconnected Ω)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hdiff : p x ≠ p y) : ¬ BalanceOn μ B p Ω :=
  fun h => hdiff (h.pressure_eq_of_vacuum hB hc hx hy)

/-- An open vacuum patch forces the curl of a real-analytic field to vanish throughout any
preconnected set meeting that patch on which the field is analytic. -/
theorem curl_eq_zero_of_analytic_vacuum_collar (hB : AnalyticOnNhd ℝ B Ω)
    (hc : IsPreconnected Ω) (hC : VacuumField C B) (hz : z ∈ Ω) (hzC : z ∈ C) :
    EqOn (fieldCurl B) 0 Ω := by
  have ha : AnalyticOnNhd ℝ (fieldCurl B) Ω := by
    intro a ha
    change AnalyticAt ℝ (fun x => curlOp (fderiv ℝ B x)) a
    simp_rw [curlOp_eq_fieldsCurl]
    exact (curlCLM.analyticAt (fderiv ℝ B a)).comp (hB a ha).fderiv
  apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz
  filter_upwards [hC.isOpen.mem_nhds hzC] with a ha
  exact hC.curl_eq_zero a ha

/-- The pressure of a static analytic magnetic field with a vacuum collar is constant on the
connected domain. Analyticity of the pressure is unnecessary. -/
theorem BalanceOn.pressure_eq_of_analytic_vacuum_collar (h : BalanceOn μ B p Ω)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hB : AnalyticOnNhd ℝ B Ω)
    (hC : VacuumField C B) (hz : z ∈ Ω) (hzC : z ∈ C) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    p x = p y := by
  have hcurl := curl_eq_zero_of_analytic_vacuum_collar hB hc hC hz hzC
  apply h.pressure_eq_of_current_zero ho hc _ hx hy
  intro a ha
  have hz' := hcurl ha
  rw [fieldCurl, curlOp_eq_fieldsCurl] at hz'
  simp only [ampereCurrent, hz', Pi.zero_apply, smul_zero]

/-- A prescribed hot-to-edge pressure contrast rejects such an analytic equilibrium. -/
theorem not_balanceOn_of_analytic_vacuum_collar_of_ne (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hB : AnalyticOnNhd ℝ B Ω) (hC : VacuumField C B) (hz : z ∈ Ω) (hzC : z ∈ C)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hdiff : p x ≠ p y) : ¬ BalanceOn μ B p Ω :=
  fun h => hdiff (h.pressure_eq_of_analytic_vacuum_collar ho hc hB hC hz hzC hx hy)

/-- Alternatively, analyticity of the pressure alone suffices: its derivative vanishes on
the vacuum patch and analytic continuation propagates this to the entire connected region. -/
theorem BalanceOn.pressure_eq_of_analytic_pressure_vacuum_collar (h : BalanceOn μ B p Ω)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hp : AnalyticOnNhd ℝ p Ω)
    (hC : VacuumField C B) (hz : z ∈ Ω) (hzC : z ∈ C) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    p x = p y := by
  have ha : AnalyticOnNhd ℝ (fderiv ℝ p) Ω := fun a ha => (hp a ha).fderiv
  apply ho.is_const_of_fderiv_eq_zero hc
    (fun a ha => (h.hasGradientAt a ha).differentiableAt.differentiableWithinAt) _ hx hy
  apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz
  filter_upwards [ho.mem_nhds hz, hC.isOpen.mem_nhds hzC] with a haΩ haC
  exact (h.hasFDerivAt_zero_of_current_eq_zero haΩ
    (ampereCurrent_eq_zero_of_vacuum hC haC μ)).fderiv

/-- Every constant scalar pressure, including a positive one, satisfies the interior balance
on a vacuum field. A pressure trace or a traction condition supplies separate boundary data. -/
theorem constant_balanceOn_of_vacuum (hμ : 0 < μ) (hB : VacuumField Ω B) (p₀ : ℝ) :
    BalanceOn μ B (fun _ => p₀) Ω := by
  refine ⟨hμ, fun a ha => ?_⟩
  simpa only [ampereCurrent_eq_zero_of_vacuum hB ha μ, ← crossBilinear_apply, map_zero,
    zero_apply] using (hasGradientAt_const (x := a) (c := p₀))

end PlasmaLean.VacuumPressure
