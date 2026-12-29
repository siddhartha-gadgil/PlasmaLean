/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteField

/-! # Measured cyclotron emission and return in a reduced-density pulse -/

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

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}
open Brightness

/-- The raw microscopic functionals use the fixed density convention
10²⁰ per cubic metre and seconds. The phase and field inside each are
the physical ones. Multiplying by a² for each change of normalization
gives energy per initial electron per original unit of time. -/
structure DiluteReading {W : Set Space} (d : Device τ b) (a : ℝ) (s : SI.System W)
    (m : Medium) (ρ t : ℝ) (z : Space) : Prop where
  emission : a^4 * Gyro.observed ((a^2)⁻¹ • s.B t z)
    (ENNReal.ofReal ((a^2)⁻¹) • SI.phase (s.u 2) t z) = m.emission t z
  spectrum : ∀ {μ}, Dipole.Observer μ →
    let B := (a^2)⁻¹ • s.B t z
    Fundamental (‖B‖^2) (Hue.scaled μ ‖B‖) ∧
    Band (firstMode d Gyro.epsVac ρ / a) (lastMode d Gyro.epsVac ρ / a) (Hue.scaled μ ‖B‖)
  opacity : ∀ {μ}, Dipole.Observer μ → ∀ w : ℝ,
    let B := (a^2)⁻¹ • s.B t z
    a^4 * returnPower (Einstein.spectrum B (Hue.scaled μ ‖B‖)) (d.diluteColour a ρ w)
      (ENNReal.ofReal ((a^2)⁻¹) • SI.phase (s.u 2) t z) = m.rate t z * w

/-- Emission per initial electron per physical second, and the physical
inverse-time coefficient of energy return, respectively. -/
theorem DiluteReading.per_second {W : Set Space} {s : SI.System W} {m : Medium} {z : Space}
    (h : d.DiluteReading a s m ρ t z) (ha : 0 < a) :
    let B := (a^2)⁻¹ • s.B t z
    let f := ENNReal.ofReal ((a^2)⁻¹) • SI.phase (s.u 2) t z
    a^2 * Gyro.observed B f = m.emission t z / a^2 ∧
    ∀ {μ}, Dipole.Observer μ → ∀ w : ℝ,
      a^2 * returnPower (Einstein.spectrum B (Hue.scaled μ ‖B‖)) (d.diluteColour a ρ w) f =
        (m.rate t z / a^2) * w := by
  dsimp only
  constructor
  · rw [← h.emission]
    field_simp
  intro μ e w
  rw [div_mul_eq_mul_div,← h.opacity e w]
  field_simp

theorem Record.dilute_reading (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (ht : t ∈ Icc (0:ℝ) 10) :
    let m := Tint.transfer x.control (loadFactor d Gyro.epsVac ρ/a) env.continuous.sqrt
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), DiluteReading d a r.system m ρ t z := by
  intro m
  filter_upwards [ae_restrict_mem env.cone.outer.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset env.cone.outer.quiet
      (Gross.quiet x r rec.protected_core.positive ht)] with z hz j
  have g := dilute_root ha env rec.protected_core.undisturbed ht hz
  have u : 0 < ‖a⁻¹ • r.system.B t z‖ := g ▸
    (lt_of_lt_of_le (by norm_num) (lower_root env z) : 0 < Real.sqrt (G z))
  have l : 0 < bottom d Gyro.epsVac ρ := lt_of_lt_of_le (by norm_num) env.bounds.1
  have y := env.extrema hz
  rw [dilute_field ha env r rec.protected_core.undisturbed ht hz] at y
  refine ⟨?_,?_,?_⟩
  · unfold m
    rw [show (a^2)⁻¹ • r.system.B t z = a⁻¹ • a⁻¹ • r.system.B t z by
      rw [smul_smul,← pow_two,inv_pow],Hue.emission_shift ha,j 2,Gyro.on_core x ht,
      Tint.emitted x.control _ _ ht,g]
  · intro μ e
    dsimp only
    rw [physical_norm ha]
    have v := Hue.resonant e (div_pos u ha)
    obtain ⟨lo,hi,y'⟩ := Hue.range_shift ha l y
    unfold firstMode lastMode
    rw [← lo,← hi]
    exact ⟨v,v.band (by positivity) y'⟩
  intro μ e w
  have v := Hue.range y u.le
  dsimp only
  unfold m diluteColour colour firstMode lastMode
  rw [← Hue.spectrum_eq,physical_norm ha,Hue.return_shift ha,j 2,Hue.core x ht e u v.1 v.2,
    Tint.rate x.control _ _ ht,g,div_div_eq_mul_div]
  ring

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
