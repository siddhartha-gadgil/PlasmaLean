/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinReading
public import PlasmaLean.Design.CircularMovingGraphRelGreyScenarios

/-! # Thermal response measured on a protected part of the pulse -/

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



/-- Response per keV of incident brightness from the SI phase and
field at the observation point. -/
def brightnessReading {W : Set Space} (s : SI.System W) (t : ℝ) (z : Space) :=
  Einstein.read (s.B t z) (SI.phase (s.u 2) t z)

def brightnessPoint {W : Set Space} (s : SI.System W) (t : ℝ) (z : Space) :=
  gyroReading s t z / brightnessReading s t z

theorem Record.brightness_read (rec : d.Record p o draw E₀ B₀ Z F r)
    (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (quietCore d.v (SI.light*Λ)),
      brightnessReading r.system t z = response x.control t * ‖r.system.B t z‖^2 ∧
      ∀ {S : ℝ → Measure ℝ} {θ : ℝ → ℝ} {T : ℝ}, Flat (r.system.B t z) S θ T →
        returnPower S θ (SI.phase (r.system.u 2) t z) = T * brightnessReading r.system t z := by
  filter_upwards [Gross.quiet x r rec.protected_core.positive ht] with z hz
  rw [brightnessReading,hz 2]
  exact ⟨read_core x ht _,fun f => return_core x ht f⟩

/-- The response, temperature and sign test use only measured moments.
The flat-brightness hypothesis applies to the separate spectral law. -/
structure BrightnessTest {W : Set Space} (s : SI.System W) (c : Rel.Control)
    (M t : ℝ) (z : Space) : Prop where
  amplitude : brightnessReading s t z = response c t * ‖s.B t z‖^2
  bounds : brightnessReading s t z ∈ Icc (1.6:ℝ) (0.43*M)
  temperature_eq : brightnessPoint s t z = Einstein.temperature c t
  range : brightnessPoint s t z ∈ Ioo (10.37:ℝ) 21.1
  comparison : brightnessPoint s t z ∈ Icc (0.62*c.k t) (2/3*c.k t)
  heating : ∀ {S : ℝ → Measure ℝ} {θ : ℝ → ℝ} {T : ℝ}, Flat (s.B t z) S θ T →
    returnPower S θ (SI.phase (s.u 2) t z) = T * brightnessReading s t z
  threshold : ∀ {S : ℝ → Measure ℝ} {θ : ℝ → ℝ} {T : ℝ}, Flat (s.B t z) S θ T →
    let L := gyroReading s t z - returnPower S θ (SI.phase (s.u 2) t z)
    (0 < L ↔ T < brightnessPoint s t z) ∧ (L = 0 ↔ T = brightnessPoint s t z) ∧
      (L < 0 ↔ brightnessPoint s t z < T)

theorem Record.brightness (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), BrightnessTest r.system x.control M t z := by
  filter_upwards [ae_restrict_mem env.cone.outer.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet (rec.gyro_read ht),
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet (rec.brightness_read ht)]
    with z hz emission observed
  have g := env.agrees r rec.protected_core.undisturbed t ht z hz
  have lo : 4 ≤ ‖r.system.B t z‖^2 := g ▸ env.lower z
  have hi : ‖r.system.B t z‖^2 ≤ M := g ▸ env.upper z
  have f : 0 < ‖r.system.B t z‖^2 := by linarith only [lo]
  have u := response_bounds x.control ht
  have w : brightnessPoint r.system t z = Einstein.temperature x.control t := by
    rw [brightnessPoint,observed.1,emission,mul_div_mul_right _ _ f.ne']
    rfl
  refine ⟨observed.1,?_,w,w.symm ▸ temperature_bounds x.control ht,
    w.symm ▸ temperature_comparison x.control ht,observed.2,?_⟩
  · rw [observed.1]
    constructor
    · exact (by norm_num : (1.6:ℝ) ≤ 0.4 * 4).trans
        (mul_le_mul u.1 lo (by norm_num) (response_pos x.control ht).le)
    exact mul_le_mul u.2 hi f.le (by norm_num)
  intro S θ T flat L
  have p : 0 < brightnessReading r.system t z := by
    rw [observed.1]; exact mul_pos (response_pos x.control ht) f
  unfold L
  rw [observed.2 flat,brightnessPoint,sub_pos,lt_div_iff₀ p,sub_eq_zero,
    eq_div_iff p.ne',sub_neg,div_lt_iff₀ p]
  exact ⟨Iff.rfl,eq_comm,Iff.rfl⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
