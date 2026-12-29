/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinMedium

/-! # Band-integrated transfer along rays using the physical field -/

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
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



/-- Retarded solution using the continuous SI field representative
on the core and the two calibrated temporal moments. -/
def bandIntensity {W : Set Space} {a : Preparation} {u : ℝ}
    (s : SI.System W) (x : Zone a u 1) (n t : ℝ) (z v : Space) :=
  let f := fun r => emitted s x r (z-(t-r) • v)
  let g := fun r => response x.control r * ‖s.B 0 (z-(t-r) • v)‖^2 / n
  along g f (Brightness.source x.control n 0) t

theorem Record.local_band (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (n : ℝ)
    (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)
    {v : Space} (hv : ‖v‖ ≤ SI.light) :
    (Brightness.transfer x.control n env.continuous).intensity
      (Brightness.source x.control n 0) t z v = bandIntensity r.system x n t z v := by
  unfold Medium.intensity Medium.beam bandIntensity
  apply along_congr ht.1
  · intro u hu
    dsimp only
    rw [Brightness.rate x.control env.continuous n ⟨hu.1,hu.2.trans ht.2⟩,ray_point,
      env.agrees r rec.protected_core.undisturbed 0 (by norm_num) _
        (env.cone.ray t ht u hu z hz v hv)]
  intro u hu
  dsimp only
  rw [Brightness.emitted x.control env.continuous n ⟨hu.1,hu.2.trans ht.2⟩,ray_point,emitted,
    env.agrees r rec.protected_core.undisturbed 0 (by norm_num) _
      (env.cone.ray t ht u hu z hz v hv)]

/-- The continuous representative agrees with the SI phase
measurement at each time, almost everywhere on the entire outer tube. -/
theorem Record.band_read (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (n : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    let m := Brightness.transfer x.control n env.continuous
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), BrightnessTest r.system x.control M t z ∧
      gyroReading r.system t z = m.emission t z ∧
      m.rate t z = brightnessReading r.system t z / n := by
  intro m
  filter_upwards [ae_restrict_mem env.cone.outer.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet (rec.gyro_read ht),
    rec.brightness env ht] with z hz j b
  have g := env.agrees r rec.protected_core.undisturbed t ht z hz
  unfold m
  rw [Brightness.rate x.control env.continuous n ht,
    Brightness.emitted x.control env.continuous n ht,g,j,b.amplitude]
  exact ⟨b,rfl,rfl⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
