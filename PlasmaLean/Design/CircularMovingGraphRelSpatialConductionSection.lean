/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionWidth

/-! # Absolute currents through parallel meridional sections -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

def stackEquiv : Cone.Tangent × ℝ ≃ᵐ Space where
  toFun := Function.uncurry Column.stack
  invFun := fun x => (Column.lateral x,x 2)
  left_inv := by
    rintro ⟨v,s⟩
    simp only [Function.uncurry_apply_pair,Column.stack_axis,Column.lateral_stack]
  right_inv := Column.stack_lateral
  measurable_toFun := Column.stack_meas
  measurable_invFun := Column.lateral_meas.prodMk (by fun_prop)

def swap12 : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1:Fin 3) 2)

/-- Cartesian coordinates (radial, vertical) in a plane at transverse
offset `s` in metres. The half-plane restriction is imposed on the density. -/
def slice : Cone.Tangent × ℝ ≃ᵐ Space :=
  stackEquiv.trans swap12.toMeasurableEquiv

theorem slice_zero (q : Cone.Tangent × ℝ) : slice q 0 = q.1 0 := by rfl
theorem slice_one (q : Cone.Tangent × ℝ) : slice q 1 = q.2 := by rfl
theorem slice_two (q : Cone.Tangent × ℝ) : slice q 2 = q.1 1 := by rfl

theorem slice_preserving : MeasurePreserving slice (volume.prod volume) volume :=
  swap12.measurePreserving.comp Column.stack_preserving

/-- Integral over a plane, used up to null sets of offsets. -/
def plane (F : Space → ℝ) (s : ℝ) := ∫ q : Cone.Tangent, F (slice (q,s))

variable {F : Space → ℝ} {g : ℝ → ℝ} {B : ℝ}

theorem slice_int (i : Integrable F) :
    Integrable (F ∘ slice) (volume.prod volume) :=
  slice_preserving.integrable_comp_of_integrable i

theorem plane_int (i : Integrable F) : Integrable (plane F) :=
  (slice_int i).integral_prod_right

theorem plane_norm (i : Integrable F) :
    (∫ s, ‖plane F s‖) ≤ ∫ z, ‖F z‖ := by
  rw [← slice_preserving.integral_comp slice.measurableEmbedding (fun z => ‖F z‖),
    integral_prod_symm (fun z => ‖F (slice z)‖) (slice_int i).norm]
  exact integral_mono (plane_int i).norm (slice_int i).norm.integral_prod_right
    (fun s => norm_integral_le_integral_norm _)

theorem product_int (i : Integrable F) (m : Measurable g) (b : ∀ s, ‖g s‖ ≤ B) :
    Integrable (fun z => g (z 1) * F z) := by
  apply i.bdd_mul (m.comp (show Measurable (fun z : Space => z 1) by
    fun_prop)).aestronglyMeasurable
  filter_upwards with z using b _

theorem plane_weight (i : Integrable F) (m : Measurable g) (b : ∀ s, ‖g s‖ ≤ B) :
    (∫ z, g (z 1) * F z) = ∫ s, g s * plane F s := by
  rw [← slice_preserving.integral_comp slice.measurableEmbedding (fun z => g (z 1) * F z),
    integral_prod_symm (fun z => g (slice z 1) * F (slice z)) (slice_int (product_int i m b))]
  simp only [slice_one,plane,integral_const_mul]

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- The kinetic conduction current in amperes through the half-plane
x₀ > 0, x₁ = s with positive e₁ orientation, defined for a.e. offset. -/
def amperes (t : ℝ) := plane (flow r t)

theorem amperes_integrable (he : 0 < ε) (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    Integrable (amperes r t) :=
  plane_int (flow_slice r he pl ht).1

/-- For any one time, integrate the *absolute* currents over the offsets.
For an interval of offsets of length proportional to the device size the
mean absolute current is therefore at most linear in that size. -/
theorem amperes_bound (he : 0 < ε) (pl : 0 < Λ) {M : ℝ} (w : CollarBound v M Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ s, ‖amperes r t s‖) ≤ cap ε P N L * (M * (SI.light*Λ)^2) := by
  obtain ⟨i,b⟩ := flow_slice r he pl ht
  exact (plane_norm i).trans (b.trans (mul_le_mul_of_nonneg_left w (cap_nonneg ..)))

theorem current_sections (he : 0 < ε) (pl : 0 < Λ)
    {h : ℝ} {f : ℝ → ℝ} (p : Profile h f) {t : ℝ} (ht : t ∈ Icc 0 10) :
    currentSI r (cut f) t =
      ∫ s, weighted (SI.light*Λ) f s * amperes r t s := by
  obtain ⟨B,_,b⟩ := p.bound
  rw [current_eq r pl]
  exact plane_weight (flow_slice r he pl ht).1
    (weighted_cont _ p.regular.continuous).measurable (weighted_bound (mul_pos light_pos pl) b)


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
