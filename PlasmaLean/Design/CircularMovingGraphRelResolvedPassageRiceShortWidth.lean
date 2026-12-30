/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortIntegrate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortPrompt
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSize

/-! # Physical volume of a short light-travel band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

open Detector
variable {B : Space → Space} {κ : Collar B} {U : Set Space} {N C H K : ℝ}

theorem width_small (p : 0 < ℓ) :
    wide (Gross.region A ℓ) Δ ⊆
      Dilation.back ℓ ⁻¹' thickening (3*(SI.light*Δ)/ℓ) (frontier A) := by
  let h : Space ≃ₜ Space := Homeomorph.smulOfNeZero ℓ p.ne'
  have e : frontier (Gross.region A ℓ) = (fun x : Space => ℓ • x) '' frontier A :=
    (h.image_frontier A).symm
  intro x a
  obtain ⟨u,q,m⟩ := mem_thickening_iff.mp a
  rw [e] at q
  obtain ⟨y,z,rfl⟩ := q
  refine mem_thickening_iff.mpr ⟨y,z,?_⟩
  change dist (ℓ⁻¹ • x) y < _
  have i : dist (ℓ⁻¹ • x) y = dist x (ℓ • y) / ℓ := by
    calc
      _ = ‖ℓ⁻¹ • (x - ℓ • y)‖ := by rw [smul_sub,inv_smul_smul₀ p.ne',dist_eq_norm]
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,dist_eq_norm,div_eq_inv_mul]
  rw [i]
  exact div_lt_div_of_pos_right m p

theorem band_volume (a : Cuts.Regular A) :
    ∃ C > (0:ℝ), ∀ᶠ ℓ in atTop, ∀ Δ ∈ Ioc (0:ℝ) 1, ∀ D : Set Space,
      volume.real (wide (Gross.region A ℓ) Δ ∩ D) ≤ C * Δ * ℓ^2 := by
  obtain ⟨c,q,f⟩ := a.layer
  have l := light_pos
  refine ⟨3*SI.light*c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3*SI.light)] with ℓ e
  have p := lt_of_lt_of_le (by positivity : 0 < 3*SI.light) e
  intro Δ k D
  let u := 3*(SI.light*Δ)/ℓ
  have y : 0 < u := by have := k.1; unfold u; positivity
  have z : u ≤ 1 := by
    apply (div_le_iff₀ p).mpr
    nlinarith [k.2]
  have m := f u ⟨y,z⟩
  have w := a.bd.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  let T := thickening u (frontier A)
  have h : volume (Dilation.back ℓ ⁻¹' T) ≠ ⊤ := by
    rw [← Dilation.scaled_region p]
    exact ne_of_lt ((measure_mono (image_mono
      (thickening_subset_cthickening u (frontier A)))).trans_lt
      (w.cthickening.image (show Continuous (fun x : Space => ℓ • x) by fun_prop)).measure_lt_top)
  refine (measureReal_mono (inter_subset_left.trans (width_small (A:=A) p)) h).trans ?_
  rw [Dilation.volume_scale p isOpen_thickening.measurableSet]
  have r : volume.real T ≤ c * u :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top m).trans_eq (ENNReal.toReal_ofReal (by positivity))
  exact (mul_le_mul_of_nonneg_left r (pow_pos p 3).le).trans_eq (by
    unfold u
    field_simp)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
