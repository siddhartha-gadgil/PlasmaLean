/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseEM

/-! # Charged momentum flux of the six-species nonlinear cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Rel.Kernel Rel.Kernel.Local.Reaction
open scoped RealInnerProductSpace

/-- One species contributes its uncentred momentum flux. The distribution
is measured in units of the reference electron density. -/
def component (i : Fin 6) (u : Cell) (X Y : Space) : ℝ :=
  integralTest (place i (stressTest (masses i) X Y)) u

/-- Charged particle stress in pascals. Includes thermal ash and fast helium.
Neutral products are excluded, as in `Zone.pascalTensor`. -/
def charged (u : Cell) (X Y : Space) : ℝ :=
  pressureUnit * (component 0 u X Y + component 1 u X Y + component 3 u X Y +
    component 2 u X Y + component 4 u X Y)

theorem component_eq (i : Fin 6) (u : Cell) (X Y : Space) :
    component i u X Y = ∫ p, u (i,p) * stressTest (masses i) X Y p := by
  rw [component,integralTest,← place_integral i]
  apply integral_congr_ae
  filter_upwards with z
  rcases z with ⟨j,p⟩
  by_cases h : j = i <;> simp [place,h]

theorem charged_zero (X Y : Space) : charged 0 X Y = 0 := by
  have e (i : Fin 6) : component i 0 X Y = 0 := by
    rw [component,integralTest]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p hp
    rw [hp,Pi.zero_apply,zero_mul]
  simp [charged,e]

theorem component_inventory {n : ℝ} (w : Rel.Kernel.Zone a c n)
    {t : ℝ} (ht : t ∈ Icc 0 10) (i : Fin 6) (X Y : Space) :
    component i ((inventory w).cell t) X Y =
      n * stress (speciesLaw w i t) (masses i) X Y := by
  rw [component_eq]
  exact (inventory w).test ht i _ (stressTest_cont (masses_pos i) X Y).measurable

/-- The actual five charged populations in a homogeneous cell give the
prescribed tensor at every time, including after the burn starts. -/
theorem charged_inventory {n : ℝ} (w : Rel.Kernel.Zone a c n)
    {t : ℝ} (ht : t ∈ Icc 0 10) (X Y : Space) :
    charged ((inventory w).cell t) X Y = 512696.52288*n*⟪X,Y⟫ := by
  rw [← w.pressure_constant ht,← w.pascal_tensor ht,Zone.pascalTensor,Zone.totalStress,
    ← w.electronFlow_eq ht]
  simp only [charged,component_inventory w ht,← mul_add]
  rw [← mul_assoc,pressureUnit]
  exact congrArg₂ (· * ·) (by ring) rfl

/-- This observable uses the simultaneous representative of the nonlinear
solution, evaluated at physical space points. -/
def stressSI (t : ℝ) (X Y : Space) (z : Space) :=
  charged (r.cells t (Spatial.back z)) X Y

def equilibriumStress (v : TraceVacuum l j A₀ B₀ D₀ E₀) (d : ℝ) (X Y z : Space) :=
  v.pressure 512696.52288 461426.870592 (Dilation.back d z) * ⟪X,Y⟫

theorem stress_piece {t : ℝ} (ht : t ∈ Icc 0 10) {z : Space}
    (h : Operation.LocalPiece (Operation.restore r.cells) x y
      (Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z)
      (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w) t z) (X Y : Space) :
    r.stressSI t X Y z = equilibriumStress v (SI.light*Λ) X Y z := by
  classical
  change charged (Operation.restore r.cells t z) X Y = _
  unfold equilibriumStress TraceVacuum.pressure
  by_cases e : Dilation.back (SI.light*Λ) z ∈ core v.R v.z
  · rw [h.first e,charged_inventory _ ht,piecewise_eq_of_mem _ _ _ e,mul_one]
  rw [piecewise_eq_of_notMem _ _ _ e]
  by_cases o : Dilation.back (SI.light*Λ) z ∈ core v.S v.w
  · rw [h.second o e,charged_inventory _ ht,piecewise_eq_of_mem _ _ _ o]
    ring
  rw [h.outside o,charged_zero,piecewise_eq_of_notMem _ _ _ o,zero_mul]

theorem charged_same {u v : Cell} (h : Perturb.Same u v) (X Y : Space) :
    charged u X Y = charged v X Y := by
  simp only [charged,component_eq,h.stress]

theorem stress_initial :
    ∀ᵐ z ∂volume, ∀ X Y, r.stressSI 0 X Y z = equilibriumStress v (SI.light*Λ) X Y z := by
  have h := r.clear.si.initial
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at h
  classical
  have ht : (0:ℝ) ∈ Icc 0 10 := by constructor <;> norm_num
  filter_upwards [h] with z hz X Y
  change charged (Operation.restore r.cells 0 z) X Y = _
  unfold equilibriumStress TraceVacuum.pressure
  by_cases e : Dilation.back (SI.light*Λ) z ∈ core v.R v.z
  · rw [charged_same (hz.first e),charged_inventory _ ht,piecewise_eq_of_mem _ _ _ e,mul_one]
  rw [piecewise_eq_of_notMem _ _ _ e]
  by_cases o : Dilation.back (SI.light*Λ) z ∈ core v.S v.w
  · rw [charged_same (hz.second o e),charged_inventory _ ht,piecewise_eq_of_mem _ _ _ o]
    ring
  rw [hz.outside o,charged_zero,piecewise_eq_of_notMem _ _ _ o,zero_mul]

theorem stress_off_collar {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ collar v (SI.light*Λ) (SI.light*13) →
      ∀ X Y, r.stressSI t X Y z = equilibriumStress v (SI.light*Λ) X Y z := by
  have h := r.clear.si.clear t ht
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at h
  exact h.mono fun _ hz k => r.stress_piece ht (hz (collar_iff.mp k).1 (collar_iff.mp k).2)

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
