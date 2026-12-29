/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyInitial

/-! # Physical generator martingales for the thermal descendant -/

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

variable {Y₁ : I → Book → ℝ}

theorem along_scale (p : 0 < κ) (z : Book) (h : 0 ≤ (z first).1)
    (t : ℝ) (g G : State → ℝ) (e : ∀ x, G (expand κ x) = g x/κ) :
    Dilated.exposure κ G z t = along g 0 (t/κ) z := by
  have b : Ioc 0 (t/κ) ∩ lived z = Ioc (z first).1 (min (t/κ) (z last).1) := by
    ext w
    exact ⟨fun a => ⟨a.2.1,le_min a.1.2 a.2.2⟩,
      fun a => ⟨⟨h.trans_lt a.1,a.2.trans (min_le_left ..)⟩,a.1,a.2.trans (min_le_right ..)⟩⟩
  rw [along,b,← clock_integral p (fun s => g (travel z s)) (z first).1 (min (t/κ) (z last).1),
    mul_min_of_nonneg _ _ p.le,mul_div_cancel₀ _ p.ne',Dilated.exposure,Dilated.launch,endTime]
  simp only [phaseAt,e]

def thermalValue (κ : ℝ) (f G : State → ℝ) (z : Chain) (t : ℝ) :=
  onAsh (fun u => kineticValue κ f G u.1.1 t - f (inlet κ u.1.1)) z

theorem thermal_test (q : Begun σ F U r Q) (p : 0 < κ) (m : u₁ ∈ Kinetic.tests y 3)
    {f G : State → ℝ} (e : ∀ x, f (expand κ x) = u₁.1 x)
    (g : ∀ x, G (expand κ x) = u₁.2.1 x/κ) :
    ∃ N : Duration κ → Chain → ℝ, Martingale N (filtration p) (l.physical κ) ∧
      ∀ᵐ z ∂l.physical κ, Continuous (fun j => N j z) ∧
        ∀ j : Duration κ, N j z = thermalValue κ f G z j.val := by
  have h := l.thermal.toProcess.equation _ m
  have v := l.waiting m
  refine ⟨_,l.activate q p h.1 (v.mono fun _ b => b.1),?_⟩
  refine Filter.Eventually.filter_mono (l.physical_ae κ) ?_
  rw [events,ae_add_measure_iff]
  refine ⟨Timeline.left_embed.ae_map_iff.mpr (ae_of_all _ fun _ => ⟨continuous_const,fun _ => rfl⟩),
    Timeline.right_embed.ae_map_iff.mpr ?_⟩
  have c : Continuous (instantAt p) :=
    (continuous_subtypeVal.div_const κ).subtype_mk (fun u => Dilute.clock_time p u.property)
  filter_upwards [l.ash_clock,v,l.ash_pull h.2] with z a b w
  change Continuous (fun j => activated p (realCorrected u₁) j z) ∧ _
  refine ⟨?_,?_⟩
  · simp only [activated_eq p z b.1,extend]
    exact (w.2.comp c).sub continuous_const
  intro j
  change activated p (realCorrected u₁) j z =
    kineticValue κ f G z.1.1 j.val - f (inlet κ z.1.1)
  rw [activated_eq p z b.1,b.2,extend,w.1,compensatedAt,kineticValue,phaseAt,inlet,e,e,
    along_scale p _ a.1.le _ _ _ g]
  rfl

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
