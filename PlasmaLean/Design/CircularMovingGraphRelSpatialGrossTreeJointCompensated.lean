/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointResidual

/-! # The conditional drift and stopped noise on launched pieces -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {s v : I} {A : Set Piece} {p : Proposal} {B : Set Enlarged} {q : ℝ≥0∞}


variable {X : ℝ → Book → ℝ} {j : Fin 3} {u : Transition.Jet State}


variable {C : Measure State}

/-- Both sides are integrable. This excludes a spurious zero caused by
the convention for a nonintegrable Bochner integral. -/
def ZeroMean (μ : Measure Piece) (A : Set Piece) (f : Piece → ℝ) :=
  IntegrableOn f A μ ∧ (∫ z in A, f z ∂μ) = 0

theorem ZeroMean.congr {f g : Piece → ℝ} (h : ZeroMean μ A f)
    (e : f =ᵐ[μ.restrict A] g) : ZeroMean μ A g :=
  ⟨h.1.congr e,(integral_congr_ae e).symm.trans h.2⟩

theorem Partition.noise_eq (h : Partition D y i F C μ)
    (d : Regular D) (p : WeakSDE D y i F U) (j : Fin 3) (s v : I) :
    changeOn (compensatedAt (momentumJet y i j)) s v =ᵐ[μ] stoppedNoise y i j s v := by
  have q := (p.toProcess.equation _ (momentum_test y i j)).2
  rw [← p.projection] at q
  filter_upwards [h.tracks d p,h.inherit (ae_of_ae_map measurable_fst.aemeasurable q)] with z g b
  rw [stoppedNoise,noise_sub,b.1,b.1,stop_value g,stop_value g]
  rfl

/-- Both the stopped martingale part and the drift-compensated measured
motion have zero conditional mean on every launched past event. -/
theorem stopped_drift (d : Regular D) (p : WeakSDE D y i F U)
    (m : Measurable r) (b : ∀ x, r x ≤ 3) (n : ℕ)
    (j : Fin 3) (k : s ≤ v) (a : Seen s A) :
    let μ := rounds r (whole F) n
    ZeroMean μ A (stoppedNoise y i j s v) ∧ ZeroMean μ A (residualMotion y i j s v) := by
  let μ := rounds r (whole F) n
  have g := partition_n d p m b n
  obtain ⟨f,l⟩ := stopped_tests d p m b n (momentum_test y i j)
  have c : ZeroMean μ A (changeOn (compensatedAt (momentumJet y i j)) s v) :=
    ⟨(f s v).integrableOn,l s v k A a⟩
  have u := c.congr (ae_restrict_of_ae (g.noise_eq d p j s v))
  refine ⟨u,u.congr ?_⟩
  filter_upwards [ae_restrict_mem a.meas,ae_restrict_of_ae (g.tracks d p)] with z h q
  exact (residual_noise q (a.begun _ h) k j).symm

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
