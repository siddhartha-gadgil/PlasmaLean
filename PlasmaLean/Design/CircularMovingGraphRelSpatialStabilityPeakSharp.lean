/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCeiling

/-! # Sharp, all-interval peak-current criterion from path work -/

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


variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}

open Stability.Peak
variable {X : ℝ}


variable {τ η : ℝ} {d : Device τ b}
    {x' : Rel.Kernel.Zone d.a c 1} {y' : Rel.Kernel.Zone d.a c 0.9}
    {m : MeteredRun d.v d.H x' y' ε P P₀ R N Q L s rate d.W C Λ tol}

theorem Law.interval (a : Law r M z₀) (ht : t ∈ Icc (0:ℝ) 10)
    (hu : u ∈ Icc (0:ℝ) 10) (lt : t < u) :
    (∫ w in Ioc t u, ‖sectionCurrent r z₀ w‖) ≤ M * (u-t) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have g := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (s:=Ioo t u) measure_Ioo_lt_top (f:=fun w => ‖sectionCurrent r z₀ w‖) (C:=M)
    (fun w h => by
      rw [norm_norm,Real.norm_eq_abs]
      exact a.bound w ⟨ht.1.trans_lt h.1,h.2.trans_le hu.2⟩)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr lt.le)] at g
  exact g

/-- The pointwise section representative uses the derivative convention.
The absolute integral needs no convention at exceptional times. The ordinary
plane current is bounded for every time and almost every offset. -/
theorem PhysicalCurrents.work (q : PhysicalCurrents d κ ρ ε Λ)
    (sg : Sample.Singular L rate) (h : Works m.run X)
    (p : 0 < η) (a : amplitude κ ρ ε η (cap ε P N (physical (chargeUnit ε) P₀ Q X)) < d.l) :
    (∀ t ∈ Icc 0 10, ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
      ‖amperes m t z‖ < η * |linkedSI d ε Λ|) ∧
    ∀ z ∈ Ioo (-SI.light) SI.light,
      (∀ t ∈ Ioo 0 10, |sectionCurrent m z t| < η * |linkedSI d ε Λ|) ∧
      ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10, t < u →
        (∫ w in Ioc t u, ‖sectionCurrent m z w‖) < η * |linkedSI d ε Λ| * (u-t) := by
  obtain ⟨k,l,j⟩ := q sg m _ h.late
  have o := j η p a
  refine ⟨fun t ht => (k.ceiling.2 t ht).mono (fun _ g => g.trans_lt o),?_⟩
  intro z hz
  refine ⟨fun t ht => ((l z hz).bound t ht).trans_lt o,?_⟩
  intro t ht u hu lt
  exact ((l z hz).interval ht hu lt).trans_lt (mul_lt_mul_of_pos_right o (sub_pos.mpr lt))

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
