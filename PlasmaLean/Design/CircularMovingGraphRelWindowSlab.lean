/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowLocation

/-! # Absolute current through one finite strip at every instant -/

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

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- The center is specified in light-seconds, the half-width in metres. -/
def strip (a b : ℝ) := Ioo (SI.light*a - b) (SI.light*a + b)

variable {a₁ b h M : ℝ}

def slabAt (a b : ℝ) : Set Space := (fun z : Space => z 1) ⁻¹' strip a b

theorem slab_meas (a b : ℝ) : MeasurableSet (slabAt a b) :=
  measurableSet_Ioo.preimage (by fun_prop : Measurable (fun z : Space => z 1))

theorem slab_weight (pb : b ≤ SI.light * 20) {z : Space} (m : z ∈ slabAt a₁ b) :
    (1:ℝ)/2 ≤ screen a₁ (Spatial.back z) := by
  apply screen_near
  change |SI.light⁻¹ * z 1 - a₁| ≤ 20
  change z 1 ∈ Ioo (SI.light*a₁ - b) (SI.light*a₁ + b) at m
  obtain ⟨e,f⟩ := m
  have pos := light_pos
  rw [abs_le]
  constructor <;> field_simp <;> linarith

/-- The same position works over the pulse and for all measured runs. -/
theorem local_absolute (he : 0 < ε) (sg : Singular L rate) (pl : 0 < Λ)
    (m : Located v h M Λ a₁) (pb : b ≤ SI.light * 20) (ht : t ∈ Icc 0 10)
    {F : Space → ℝ} (i : Integrable F) (d : ∀ z, ‖F z‖ ≤ ‖densitySI r t z‖) :
    (∫ z in slabAt a₁ b, ‖F z‖) ≤ 160*π*SI.light * (carrierSI * M / h * (SI.light*Λ)) := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  have ms : MeasurableSet S := (collar_compact v (mul_pos light_pos pl) _).measurableSet
  have p := screen_slow a₁
  have c := carrierSI_pos
  have a : ∀ᵐ z, (slabAt a₁ b).indicator (fun z => ‖F z‖) z ≤
      S.indicator (fun z => (2*carrierSI) * loadAt r (screen a₁) t z) z := by
    filter_upwards [off r he ht] with z e
    by_cases g : z ∈ slabAt a₁ b
    · rw [indicator_of_mem g]
      by_cases j : z ∈ S
      · rw [indicator_of_mem j,loadAt,← mul_assoc]
        refine ((d z).trans (density_carriers r t z)).trans ?_
        exact mul_le_mul_of_nonneg_right (by nlinarith [slab_weight pb g]) (carrier_pos r t z)
      rw [indicator_of_notMem j]
      exact (d z).trans_eq (by rw [e j,norm_zero])
    rw [indicator_of_notMem g]
    apply indicator_nonneg
    intro y _
    exact mul_nonneg (by positivity) (mul_nonneg (p.range _).1 (carrier_pos r t _))
  rw [← integral_indicator (slab_meas a₁ b)]
  refine (integral_mono_ae (i.norm.indicator (slab_meas a₁ b))
    (((load_int r p t).const_mul _).indicator ms) a).trans ?_
  rw [integral_indicator ms,integral_const_mul]
  have f := (stock_geometry r p sg pl ht).trans (mul_le_mul_of_nonneg_left m.2 (by norm_num))
  exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2*carrierSI)).trans_eq (by ring)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
