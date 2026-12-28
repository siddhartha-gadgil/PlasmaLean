/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMagnetic

/-! # Ideal second variation at the physical magnetic amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial Stress Forms GraphMetric.Dilation Vacuum Newton Frequency WallVacuum
open CoilControl.SmoothBoundary Fields.QSRank CurvedFace
open scoped RealInnerProductSpace
namespace Amplitude


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
  {W U V D : Set Space} {b p q C L d : ℝ}
  {f g : Label} {X Y : Space → Space}

/-- Physical plasma and vacuum magnetic variations are measured in tesla. -/
def magnetic (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space)
    (L d : ℝ) (X Y T : Space → Space) :=
  Load.energy (Dilation.back L ⁻¹' core v.R v.z) (frozen X (d • (v.F ∘ Dilation.back L))) +
  Load.energy (Dilation.back L ⁻¹' (core v.S v.w \ core v.R v.z)) (frozen Y (d • (v.G ∘ Dilation.back L))) +
  Load.energy (Dilation.back L ⁻¹' (W \ core v.S v.w)) T

/-- Twice the ideal energy with SI pressure and permeability. -/
def quadratic (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space)
    (L ε : ℝ) (f g : Label) (X Y T : Space → Space) (γ p q : ℝ) :=
  let d := magneticUnit ε
  (permeability ε)⁻¹ * (magnetic v W L d X Y T +
    Load.potential (normalJump (L • Forms.torusMap v.R v.z) (movedNormal Ψ i)
      (d • (v.F ∘ Dilation.back L)) (d • (v.G ∘ Dilation.back L))) f +
    Load.potential (normalJump (L • Forms.torusMap v.S v.w) (movedNormal Ψ o)
      (d • (v.G ∘ Dilation.back L)) (d • ((H+v.correction.Y) ∘ Dilation.back L))) g) +
  scaledCompression v L X Y γ p q

/-- The physical response minimizes the physical magnetic norm under the
flux constraints from the actual exterior trace in tesla. -/
def response (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (W : Set Space) (L ε : ℝ) (g : Label)
    (T : ShellL2 (Dilation.back L ⁻¹' (W \ core v.S v.w))) : Prop :=
  Least (Dilation.back L ⁻¹' (W \ core v.S v.w))
    (fun a => -facePair (L • Forms.torusMap v.S v.w)
      (magneticUnit ε • ((H+v.correction.Y) ∘ Dilation.back L)) g a) T

theorem magnetic_scale {T : ShellL2 (Dilation.back L ⁻¹' (W \ core v.S v.w))} :
    magnetic v W L d X Y (d • T : ShellL2 _) = d^2 * scaledMagnetic v W L X Y T := by
  have a : ⇑(d • T : ShellL2 _) =ᵐ[volume.restrict (Dilation.back L ⁻¹' (W \ core v.S v.w))]
      d • ⇑T := Lp.coeFn_smul _ _
  rw [magnetic,curl,curl,energy_ae a,Load.energy_smul,Load.energy_smul,Load.energy_smul,
    scaledMagnetic,mul_add,mul_add]

theorem quadratic_eq {T : ShellL2 (Dilation.back L ⁻¹' (W \ core v.S v.w))}
    (he : 0 < ε) (γ : ℝ) :
    quadratic v H i o Ψ W L ε f g X Y (magneticUnit ε • T : ShellL2 _) γ p q =
      scaledQuadratic v H i o Ψ W L f g X Y T pulsePermeability γ p q := by
  simp only [quadratic,scaledQuadratic,magnetic_scale,jump,← mul_add,← magnetic_match he]
  have hd := magnetic_positive he
  rw [mul_inv,← mul_assoc,mul_right_comm _ pulsePermeability⁻¹,inv_mul_cancel₀ (by positivity),one_mul]

theorem unique {T : ShellL2 (Dilation.back L ⁻¹' (W \ core v.S v.w))}
    (he : 0 < ε) (u : ∀ Z, ScaledResponse v H W L g Z → Z = T)
    {Z} (z : response v H W L ε g Z) : Z = magneticUnit ε • T := by
  have hd := magnetic_positive he
  have inv := least z (inv_pos.mpr hd)
  rw [inv_smul_smul₀ hd.ne'] at inv
  rw [← u _ inv,smul_inv_smul₀ hd.ne']

end Amplitude

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
