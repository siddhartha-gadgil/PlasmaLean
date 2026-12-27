/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPatch
public import PlasmaLean.Design.CircularMovingGraphRelGateBudgetSpace
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPatch

/-! # Sensor and reaction observables on translated pulse cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)

variable {T R : ℝ} {K : Set Spacetime} {s : Sensors} {P : Parameters}
    {U : ℕ → Spacetime → Mild.Cell} {u : Spacetime → Mild.Cell} {f : ℕ → ℝ → Total}
    {ψ : Spacetime → Flight.Species.Momentum → ℝ} {c : ℕ → Space}

namespace RegionalLimit

variable (h : RegionalLimit (volume.restrict K) P s R U u)
    (b : Calibrated) (p : 0 ≤ T) (m : MeasurableSet K) (k : K ⊆ Mild.Pulse.slab T)
    (e : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      U n (WithLp.toLp 2 (t,x)) = atPoint (f n t) (x + c n))
    (fk : volume K < ⊤)

include h e p m k fk

/-- Strong convergence of the tested physical source identifies the
space-time integral of each actual pulse on the translated patch. -/
theorem pulse_law (d : LabTest (volume.restrict K) ψ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x, patch K
      (fun v w => ∫ y, s.law b P (atPoint (f n v) (w + c n)) y *
        ψ (WithLp.toLp 2 (v,w)) y ∂μ) t x)
      atTop (𝓝 (∫ z in K, ∫ y, s.law b P (u z) y * ψ z y ∂μ)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  apply (h.law b d).patch_limit p m k
  intro n
  filter_upwards [e n] with t j
  filter_upwards [j] with x l
  rw [l]

/-- The physical cooling loss used in the pulse energy equation converges
on every such patch, without assuming a lower bound on local density. -/
theorem pulse_loss :
    Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x, patch K
      (fun v w => Mild.Pulse.localLoss s b P (atPoint (f n v) (w + c n))) t x)
      atTop (𝓝 (∫ z in K, Mild.Pulse.localLoss s b P (u z))) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  refine (h.removed b).patch_limit p m k ?_
  intro n
  filter_upwards [e n] with t j
  filter_upwards [j] with x l
  rw [l]
  rfl

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
