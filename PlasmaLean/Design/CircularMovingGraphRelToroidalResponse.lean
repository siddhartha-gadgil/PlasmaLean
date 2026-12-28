/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelToroidalAbsolute

/-! # A uniform response and Maxwell displacement law for closed probes -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {h M : ℝ} {G : Space → Space}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- The limit is measured in amperes. The same constant also bounds the
Lipschitz rate of change of the electric displacement. -/
structure Response (G : Space → Space) (limit : ℝ) : Prop where
  spatial : ∀ t ∈ Icc (0:ℝ) 10, Integrable (activity r G t) ∧
    (∫ z, ‖activity r G t z‖) < limit
  current : ∀ t ∈ Icc (0:ℝ) 10, |currentSI r G t| < limit
  time : IntegrableOn (currentSI r G) (Ioc (0:ℝ) 10)
  balance : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
    (∫ s in t..u, currentSI r G s) = flux r G t - flux r G u
  displacement : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
    HasDerivAt (flux r G) (-currentSI r G t) t
  variation : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
    |flux r G t - flux r G u| ≤ limit * |u - t|

theorem response (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (sg : Sample.Singular L rate)
    (dm : Measurable (Function.uncurry (density r)))
    (ph : 0 < h) (ready : AllClosed v W h Λ) (cb : CollarBound v M Λ)
    (g : Annular G W h) {limit : ℝ} (small : carrierSI * M / h * (SI.light*Λ) < limit) :
    Response r G limit := by
  obtain ⟨⟨A,supp,pr,e⟩,bound⟩ := ready.2 G g
  have pl := ready.1
  have m (t : ℝ) (ht : t ∈ Icc 0 10) :=
    absolute_activity r he sg pl ph cb bound ht (activity_meas r he dm pl pr e ht)
  have c (t : ℝ) (ht : t ∈ Icc 0 10) : |currentSI r G t| < limit := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm (activity r G t)).trans_lt
      ((m t ht).2.trans_lt small)
  have b (t : ℝ) (ht : t ∈ Icc 0 10) (u : ℝ) (hu : u ∈ Icc 0 10) :
      (∫ s in t..u, currentSI r G s) = flux r G t - flux r G u := by
    rw [flux_agrees r w pl supp e ht,flux_agrees r w pl supp e hu,
      ← physical_balance r w he pl pr supp ht hu]
    apply intervalIntegral.integral_congr
    intro s hs
    exact current_agrees r he pl e (uIcc_subset_Icc ht hu hs)
  refine ⟨fun t ht => ⟨(m t ht).1,(m t ht).2.trans_lt small⟩,c,?_,b,?_,?_⟩
  · apply (currentSI_integrable r he pr).congr_fun _ measurableSet_Ioc
    exact fun _ ht => (current_agrees r he pl e (Ioc_subset_Icc_self ht)).symm
  · filter_upwards [physical_displacement r w he pl pr supp,
      ae_restrict_mem measurableSet_Ioo] with t d ht
    rw [current_agrees r he pl e (Ioo_subset_Icc_self ht)]
    apply d.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact flux_agrees r w pl supp e (Ioo_subset_Icc_self hu)
  intro t ht u hu
  rw [← b t ht u hu,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  rw [Real.norm_eq_abs]
  exact (c s (uIcc_subset_Icc ht hu (Ioc_subset_Icc_self hs))).le

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
