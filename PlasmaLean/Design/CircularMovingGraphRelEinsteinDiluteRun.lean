/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteThermal

/-! # A measured reduced-density radiation group with paid physical launch -/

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
open Brightness PhotonCost

/-- The SI run is evaluated at original coordinates t,z. Its physical
coordinates after dilution are a²t,a²z. The group uses the classical
fundamental, the prescribed pitch law, and inverse-frequency brightness.
All balance and opacity assertions concern the indicated protected region. -/
structure DiluteRun (d : Device τ b) (a : ℝ) {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ tol)
    (ρ : ℝ) (m : Medium) (q : Space → ℝ)
    (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (history : PulseHistory 10) : Prop where
  positive : 0 < a
  interior : 0 < volume (axisTube (ρ/2) Λ)
  detected : ∀ t ∈ Icc (0:ℝ) 10,
    (fun z => ‖(a^2)⁻¹ • r.system.B t z‖^2) '' axisTube ρ Λ =
      (fun w => w/a^2) '' levels d Gyro.epsVac ρ
  frequencies : 0 < firstMode d Gyro.epsVac ρ/a ∧
    firstMode d Gyro.epsVac ρ/a < lastMode d Gyro.epsVac ρ/a
  stock_eq : ∀ w, Hue.perElectron a (d.diluteColour a ρ w) = w
  launch : ∀ z ∈ axisTube ρ Λ, q z ∈ Ioo (0:ℝ) 0.64 ∧
    q z = loadFactor d Gyro.epsVac ρ * ‖(a^2)⁻¹ • r.system.B 0 z‖ *
      Hue.localTemp x.control 0 ∧
    ∀ v, physicalRay a m q 0 (a^2 • z) v = q z
  debit : d.diluteDebit a ρ Λ q (p.U 1) = a^4 * PhotonCost.debit (axisTube ρ Λ) q (p.U 1)
  budget :
    let cost := PhotonCost.debit (axisTube ρ Λ) q (p.U 1)
    let lab := Cuts.mass (p.U 1) r.input.state.signals.lab 0
    ∃ paid : d.FundedProfile Λ ρ q (p.U 1) lab history,
      FinitePulsePerformance (spatialTarget p.labels.cuts.geometry)
        (addDebit history cost paid.positive.le)
  spectral : ∀ t ∈ Icc (0:ℝ) 10,
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), DiluteReading d a r.system m ρ t z
  transport : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ axisTube (ρ/2) Λ, ∀ v, ‖v‖ ≤ SI.light →
    Tint.ray m q t z v ∈ Ioo (0:ℝ) 0.91 ∧
    Tint.ray m q t z v = diluteRay a r.system x (loadFactor d Gyro.epsVac ρ) t z v ∧
    physicalRay a m q (a^2*t) (a^2 • z) v = Tint.ray m q t z v ∧
    HasDerivAt (fun u => physicalRay a m q u (a^2 • z - (a^2*t) • v + u • v) v)
      (m.emission t z/a^2 - m.rate t z/a^2 * Tint.ray m q t z v) (a^2*t)
  balance : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (axisTube (ρ/2) Λ),
    ∀ {μ}, Dipole.Observer μ →
      HasDerivWithinAt (fun u => x.thermal (u/a^2))
        ((3*x.s.energy t - x.loss t - x.control.B t)/a^2 -
          d.diluteNet a r.system ρ μ (Tint.mean m q t z) t z -
          (x.control.C t - Tint.loss m q t z)/a^2)
        (Icc 0 (a^2*10)) (a^2*t)
  transfers : ∀ z ∈ axisTube (ρ/2) Λ,
    Gyro.Split x (fun t => Tint.loss m q t z) ∧ Tint.loss m q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 < m.rate t z * Tint.mean m q t z ∧
        |Tint.loss m q t z| ≤ 0.7872 ∧
        0.11 < x.control.B t + Tint.loss m q t z ∧ 8.02 < x.control.C t - Tint.loss m q t z ∧
        (∫ n, m.emission t z - m.rate t z * Tint.ray m q t z (Grey.velocity n) ∂isotropic) =
          Tint.loss m q t z

theorem Record.dilute_budget (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (near : Nearby (loadFactor d Gyro.epsVac ρ/a) ρ Λ (fun z => Real.sqrt (G z)))
    (i : (loadFactor d Gyro.epsVac ρ/a) * Real.sqrt M ≤ 0.04) :
    d.DiluteRun a r ρ (Tint.transfer x.control (loadFactor d Gyro.epsVac ρ/a) env.continuous.sqrt)
      (Tint.seed x.control (loadFactor d Gyro.epsVac ρ/a) (fun z => Real.sqrt (G z))) p
      (o.history r) := by
  have v := div_pos (load_pos env) ha
  have w (z : Space) := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (env.upper z)) v.le).trans i
  have l := lower_root env
  have j := fun z (hz : z ∈ axisTube (ρ/2) Λ) =>
    Tint.reserve env.continuous.sqrt v l near hz (w z) x
  have u := fun z => Tint.seed_bounds x.control v l (w z)
  have b : 30*(loadFactor d Gyro.epsVac ρ/a) ∈ Ioc (0:ℝ) 0.65 := by
    exact ⟨by positivity,by linarith only [(u 0).1,(u 0).2]⟩
  have sp := edges (lt_of_lt_of_le (by norm_num) env.bounds.1) env.bounds.2.1
  refine ⟨ha,env.cone.inner.positive,
    fun _ h => dilute_detected ha env rec.protected_core.undisturbed h,
    ⟨div_pos sp.1 ha,div_lt_div_of_pos_right sp.2 ha⟩,dilute_stock ha env,?_,
    dilute_debit ha env _ _,
    rec.fund_profile env.cone.outer (Tint.seed_continuous x.control env.continuous.sqrt _).measurable
      b (fun z _ => ⟨(u z).1.le,by linarith only [(u z).2]⟩),
    fun _ ht => rec.dilute_reading ha env ht,?_,?_,j⟩
  · intro z hz
    refine ⟨⟨b.1.trans (u z).1,(u z).2⟩,rec.dilute_launch ha env _ hz,?_⟩
    intro v'
    simp [physicalRay,Dilation.back,inv_smul_smul₀ (show a^2 ≠ 0 by positivity),Tint.launch]
  · intro t ht z hz v' hv
    exact ⟨Tint.ray_bounds x.control env.continuous.sqrt v l near hz (w z) ht hv,
      rec.dilute_local ha env _ ht hz hv,physical_value ha _ _ _ _ _,physical_equation ha _ _ _ _ _⟩
  intro t ht
  filter_upwards [ae_restrict_of_ae_restrict_of_subset env.interior_sub
    (rec.dilute_reading ha env ht)] with z observed
  exact fun e => observed.thermal ha ht e _ x

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
