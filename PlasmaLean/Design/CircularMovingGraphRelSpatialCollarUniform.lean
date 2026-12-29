/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarReference

/-! # A scattering-independent energy bound on any set covering the two release layers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

namespace CollarEnergy

open Rel.Kernel.Local.Reaction

variable {τ b c : ℝ} (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q : ℝ)

/-- One family suffices for calibration. Its cutoff is fixed as the size increases. -/
def Reference : Prop :=
  ∃ L, Q < L ∧ ∀ᶠ Λ : ℝ in atTop, ∃ (s : Sensors) (C : ℝ),
    Nonempty (MeteredRun d.v d.H x y ε P P₀ R N Q L s
      (fun _ z => (0:ℝ)/z^3) d.W C Λ)

/-- Uniformity over all six collision coefficients, momentum stops and
sensor choices. The exceptional region may be enlarged, for example to the
geometrically certified tube. -/
def Bound (K Λ : ℝ) : Prop :=
  ∀ {L C tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) →
  ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
  ∀ {U : Set Space}, MeasurableSet U → volume U ≠ ⊤ → collar d.v Λ 23 ⊆ U →
  ∀ t ∈ Icc (0:ℝ) 10, (∫ z in U, cost r t z) ≤ K * volume.real U

theorem uniform (h : Reference d x y ε P P₀ R N Q) (pm : 0 ≤ P.A+10*N) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ Λ : ℝ in atTop, Bound d x y ε P P₀ R N Q K Λ := by
  obtain ⟨L,ql,l⟩ := h
  let β := fun _ : Fin 6 => (0:ℝ)
  have pos : ∀ i, 0 ≤ β i := fun _ => le_rfl
  obtain ⟨B,pb,e⟩ := field_cap d x y P P₀ R N ε ql pos
  obtain ⟨J,pj,hj⟩ := Every.weight_bound L
  let D := B^2/2 + Species.μ.real (allSlots L) * ((P.A+10*N)*J)
  have pd : 0 ≤ D := by unfold D; positivity
  refine ⟨D + 10 * |Sensors.limit P|,by positivity,?_⟩
  filter_upwards [l,e,eventually_gt_atTop (0:ℝ)] with Λ j k pl
  obtain ⟨s,C,⟨q⟩⟩ := j
  intro L' C' tol s' α a r U hu fin sub t ht
  have m : ∀ᵐ z ∂volume, cost (α:=β) q t z ≤ D := by
    filter_upwards [k q t ht] with z hz
    apply add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (by norm_num))
    refine (le_abs_self _).trans ?_
    exact integralTest_bound (q.traces.box t z) (q.traces.support t z) hj
  rw [add_mul]
  refine (compare_runs r q a pos pm pl hu fin sub ht).trans
    (add_le_add_left ?_ _)
  have g := integral_mono_ae ((ledger q pos).energy t).integrableOn
    (integrableOn_const (C:=D) fin) (ae_restrict_of_ae m)
  simpa only [setIntegral_const, smul_eq_mul, mul_comm] using g

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
