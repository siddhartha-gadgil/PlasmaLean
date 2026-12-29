/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyFiltration

/-! # Testing a stopped martingale against the larger physical past -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 512


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


open Dilated

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

/-- Once the fast path has terminated, the increment vanishes. Before
that endpoint the observation has to give the same decision on both
branches. These two facts suffice for a conditional expectation test. -/
theorem pull_stopped {g : Family → ℝ} (a : MeasurableSet[filtration p j₁] B₀)
    (b : Integrable g (s₀.physical κ))
    (c : ∀ᵐ z ∂s₀.physical κ, endTime κ z.1 < j₁.val → g z = 0) :
    (∫ z in B₀, g (family z) ∂l.physical κ) =
      ∫ z in Sum.inl ⁻¹' B₀, g z ∂s₀.physical κ := by
  have b₀ := (filtration p).le j₁ _ a
  have d := (history WithNeutron p).le j₁ _ a.1
  rw [← integral_indicator b₀,← integral_indicator d,← Tags.pull_integral
    (l.physical_family κ) (b.indicator d)]
  apply integral_congr_ae
  filter_upwards [(l.physical_family κ).quasiMeasurePreserving.ae c] with z h
  cases z with
  | inl x => rfl
  | inr x =>
    by_cases le : j₁.val ≤ endTime κ x.2.1.1
    · have e := a.2.2 x le
      change B₀.indicator _ (Sum.inr x) = (Sum.inl ⁻¹' B₀).indicator g x.2.1
      by_cases k : Sum.inl x.2.1 ∈ B₀
      · rw [indicator_of_mem (e.mpr k),indicator_of_mem (show x.2.1 ∈ Sum.inl ⁻¹' B₀ from k)]
        rfl
      rw [indicator_of_notMem (mt e.mp k),indicator_of_notMem (show x.2.1 ∉ Sum.inl ⁻¹' B₀ from k)]
    have v : g x.2.1 = 0 := h (lt_of_not_ge le)
    change B₀.indicator _ (Sum.inr x) = (Sum.inl ⁻¹' B₀).indicator g x.2.1
    have a : (Sum.inl ⁻¹' B₀).indicator g x.2.1 = 0 := by
      by_cases h : x.2.1 ∈ Sum.inl ⁻¹' B₀
      · exact (indicator_of_mem h g).trans v
      exact indicator_of_notMem h g
    rw [a]
    by_cases h : Sum.inr x ∈ B₀
    · exact (indicator_of_mem h _).trans v
    exact indicator_of_notMem h _

theorem lift_stopped (q : Begun σ F U r Q)
    (m : Martingale f₁ (history WithNeutron p) (s₀.physical κ))
    (c : ∀ᵐ z ∂s₀.physical κ, ∀ i j : Duration κ, i ≤ j →
      endTime κ z.1 < i.val → f₁ i z = f₁ j z) :
    Martingale (fun i z => f₁ i (family z)) (filtration p) (l.physical κ) := by
  have := l.physical_finite q κ
  have : IsFiniteMeasure (s₀.physical κ) := by
    rw [← (l.physical_family κ).map_eq]
    infer_instance
  have a : StronglyAdapted (filtration p) (fun i z => f₁ i (family z)) :=
    fun i => (m.stronglyAdapted i).comp_measurable (family_known p i)
  have b (i) : Integrable (fun z => f₁ i (family z)) (l.physical κ) :=
    ((l.physical_family κ).integrable_comp (m.integrable i).aestronglyMeasurable).mpr
      (m.integrable i)
  refine ⟨a,?_⟩
  intro i j e
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((filtration p).le i) (b j)
    (fun _ _ _ => (b i).integrableOn) ?_ (a i).aestronglyMeasurable
  intro B h _
  have r := l.pull_stopped (g:=fun z => f₁ i z - f₁ j z) h
    ((m.integrable i).sub (m.integrable j)) (c.mono fun z u v => sub_eq_zero.mpr (u i j e v))
  rw [integral_sub (b i).integrableOn (b j).integrableOn,
    integral_sub (m.integrable i).integrableOn (m.integrable j).integrableOn,
    m.setIntegral_eq e h.1,sub_self,sub_eq_zero] at r
  exact r

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
