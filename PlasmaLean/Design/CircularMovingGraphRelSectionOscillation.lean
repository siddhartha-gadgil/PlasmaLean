/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionCeiling

/-! # A time-Lipschitz bound for the exact electric displacement trace -/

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


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}


variable {r}

theorem Ceiling.average (cap : Ceiling r M) (he : 0 < ε) (pl : 0 < Λ)
    (sub : Ioo (z₀-b) (z₀+b) ⊆ Ioo (-SI.light) SI.light) (pb : 0 < b)
    (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u) :
    ‖Offset.mean (fun s => ∫ a in t..u, amperes r a s) z₀ b‖ ≤ M * |u-t| := by
  let B := Ioo (z₀-b) (z₀+b)
  have j : Integrable (Function.uncurry (amperes r))
      ((volume.restrict (Ioc t u)).prod (volume.restrict B)) :=
    (amperes_space_time r he pl ht hu).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have m : ∀ a ∈ Ioc t u, ‖∫ s in B, amperes r a s‖ ≤ M * (2*b) := by
    intro a h
    have p := norm_setIntegral_le_of_norm_le_const_ae (s:=B) measure_Ioo_lt_top
      (ae_restrict_of_ae_restrict_of_subset sub
        (cap.2 a ⟨ht.1.trans h.1.le,h.2.trans hu.2⟩))
    rw [show volume.real B = 2*b by
      unfold B; rw [Real.volume_real_Ioo,max_eq_left (by linarith)]; ring] at p
    exact p
  rw [Offset.mean,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2*b),
    div_le_iff₀ (by positivity),abs_of_nonneg (sub_nonneg.mpr le)]
  simp only [intervalIntegral.integral_of_le le]
  rw [← integral_integral_swap j]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top m).trans_eq ?_
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr le)]
  ring

theorem Ceiling.oscillation (cap : Ceiling r M) (wall : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (sub : Ioo (-SI.light) SI.light ⊆ band h (SI.light*Λ))
    (m : z₀ ∈ Ioo (-SI.light) SI.light)
    (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u)
    (a : RegularFlux r SI.light t) (b : RegularFlux r SI.light u) :
    ‖sharpFlux r t z₀ - sharpFlux r u z₀‖ ≤ M * |u-t| := by
  apply le_of_tendsto (sharp_limit r wall he ready sub ht hu le a b m).norm
  have k : 0 < min (SI.light-z₀) (z₀+SI.light) := lt_min (by linarith [m.2]) (by linarith [m.1])
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds k).filter_mono nhdsWithin_le_nhds] with q pq l
  apply cap.average he ready.1 _ (show 0 < q from pq) ht hu le
  rintro z ⟨hx,hy⟩
  obtain ⟨c,f⟩ := lt_min_iff.mp l
  exact ⟨by linarith,by linarith⟩

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
