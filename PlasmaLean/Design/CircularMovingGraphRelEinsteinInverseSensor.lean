/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInversePhysical

/-! # Power on the actual outer tube in the inverse-frequency group -/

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

def loadFactor (d : Device τ b) (ε ρ : ℝ) :=
  Hue.amount (firstMode d ε ρ) (lastMode d ε ρ)

/-- Inverse-frequency brightness reconstructed from an energy
per initial core electron in the common spectral band. -/
def colour (d : Device τ b) (ε ρ w : ℝ) :=
  Hue.shade (firstMode d ε ρ) (lastMode d ε ρ) (w/loadFactor d ε ρ)

theorem load_pos (env : MagneticEnvelope d ε ρ Λ M G) : 0 < loadFactor d ε ρ := by
  have g := edges (lt_of_lt_of_le (by norm_num) env.bounds.1) env.bounds.2.1
  exact Hue.amount_pos g.1.le g.2

theorem colour_stock (env : MagneticEnvelope d ε ρ Λ M G) (w : ℝ) :
    stock (colour d ε ρ w) = w := by
  have g := edges (lt_of_lt_of_le (by norm_num) env.bounds.1) env.bounds.2.1
  rw [colour,firstMode,lastMode,Hue.shade_stock g.1.le g.2.le]
  exact mul_div_cancel₀ _ (load_pos env).ne'

theorem lower_root (env : MagneticEnvelope d ε ρ Λ M G) (z : Space) :
    2 ≤ Real.sqrt (G z) := Real.le_sqrt_of_sq_le (by linarith only [env.lower z])

structure InverseReading {W : Set Space} (d : Device τ b) (s : SI.System W) (m : Medium)
    (ε ρ t : ℝ) (z : Space) : Prop where
  emission : gyroReading s t z = m.emission t z
  spectrum : ∀ {μ}, Dipole.Observer μ →
    Fundamental (‖s.B t z‖^2) (Hue.scaled μ ‖s.B t z‖) ∧
    Band (firstMode d ε ρ) (lastMode d ε ρ) (Hue.scaled μ ‖s.B t z‖)
  opacity : ∀ {μ}, Dipole.Observer μ → ∀ w : ℝ,
    returnPower (Einstein.spectrum (s.B t z) (Hue.scaled μ ‖s.B t z‖)) (colour d ε ρ w)
      (SI.phase (s.u 2) t z) = m.rate t z * w

theorem Record.inverse_reading (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (ht : t ∈ Icc (0:ℝ) 10) :
    let m := Tint.transfer x.control (loadFactor d ε ρ) env.continuous.sqrt
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), InverseReading d r.system m ε ρ t z := by
  intro m
  filter_upwards [ae_restrict_mem env.cone.outer.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet (rec.gyro_read ht),
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet
      (Gross.quiet x r rec.protected_core.positive ht)] with z hz e j
  have g := env.agrees r rec.protected_core.undisturbed t ht z hz
  have u : 0 < ‖r.system.B t z‖ := by
    have n := lower_root env z
    rw [g,Real.sqrt_sq (norm_nonneg _)] at n
    linarith only [n]
  have l : 0 < bottom d ε ρ := lt_of_lt_of_le (by norm_num) env.bounds.1
  have y := env.extrema hz
  rw [g] at y
  refine ⟨?_,?_,?_⟩
  · unfold m
    rw [e,Tint.emitted x.control _ _ ht]
    simp only [g,Real.sqrt_sq (norm_nonneg _)]
  · intro μ a
    exact ⟨Hue.resonant a u,(Hue.resonant a u).band l y⟩
  intro μ a w
  have v := Hue.range y u.le
  unfold m colour firstMode lastMode
  rw [← Hue.spectrum_eq,j 2,Hue.core x ht a u v.1 v.2,Tint.rate x.control _ _ ht]
  simp only [g,Real.sqrt_sq (norm_nonneg _)]
  ring


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
