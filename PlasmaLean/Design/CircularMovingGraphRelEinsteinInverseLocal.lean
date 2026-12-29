/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseSensor

/-! # Ray independence from the extension of the SI magnetic field -/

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




open Brightness

def inverseRay {W : Set Space} {a : Preparation} {u : ℝ}
    (s : SI.System W) (x : Zone a u 1) (n t : ℝ) (z v : Space) :=
  let f := fun r => emitted s x r (z-(t-r) • v)
  let g := fun r => Hue.rate x.control r * ‖s.B 0 (z-(t-r) • v)‖ / n
  let q := n * ‖s.B 0 (z - t • v)‖ * Hue.localTemp x.control 0
  along g f q t

theorem Record.inverse_launch (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (n : ℝ) {z : Space} (hz : z ∈ axisTube ρ Λ) :
    Tint.seed x.control n (fun y => Real.sqrt (G y)) z =
      n * ‖r.system.B 0 z‖ * Hue.localTemp x.control 0 := by
  rw [Tint.seed,Tint.source,env.agrees r rec.protected_core.undisturbed 0 (by norm_num) _ hz,
    Real.sqrt_sq (norm_nonneg _)]

theorem Record.inverse_local (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (n : ℝ)
    (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)
    {v : Space} (hv : ‖v‖ ≤ SI.light) :
    Tint.ray (Tint.transfer x.control n env.continuous.sqrt)
      (Tint.seed x.control n (fun y => Real.sqrt (G y))) t z v = inverseRay r.system x n t z v := by
  have launch := env.cone.ray t ht 0 ⟨le_rfl,ht.1⟩ z hz v hv
  rw [sub_zero] at launch
  rw [Tint.ray,rec.inverse_launch env n launch]
  unfold Medium.intensity Medium.beam inverseRay
  apply along_congr ht.1
  · intro u hu
    dsimp only
    rw [Tint.rate x.control _ n ⟨hu.1,hu.2.trans ht.2⟩,ray_point]
    simp only [env.agrees r rec.protected_core.undisturbed 0 (by norm_num) _
      (env.cone.ray t ht u hu z hz v hv),Real.sqrt_sq (norm_nonneg _)]
  intro u hu
  dsimp only
  rw [Tint.emitted x.control _ n ⟨hu.1,hu.2.trans ht.2⟩,ray_point,emitted]
  simp only [env.agrees r rec.protected_core.undisturbed 0 (by norm_num) _
    (env.cone.ray t ht u hu z hz v hv),Real.sqrt_sq (norm_nonneg _)]


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
