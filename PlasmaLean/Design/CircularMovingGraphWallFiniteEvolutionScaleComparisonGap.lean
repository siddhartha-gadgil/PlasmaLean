/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonGlobal
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterVacuum

/-! # The physical gap field in the global comparison solves the vacuum equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {U : ℝ}

theorem gap_initial (h : Homology.Pulse w ρ σ T ε η k P) {s : ℝ}
    (hs : s ∈ Icc 0 T) {Y : Space → Space}
    (g : Gap.Static (w.W \ Plasma w) (w.H + w.v.correction.Y) (P s) Y) :
    Y =ᵐ[volume.restrict (w.W \ Plasma w)] (w.H + w.v.correction.Y) := by
  have u (t : ℝ) (ht : t ∈ Icc 0 T) :
      (Drift.paths P).gap t '' frontier (Plasma w) = frontier (Plasma w) := by
    have y : frontier (Plasma w) ⊆ (Plasma w)ᶜ := by
      rw [frontier,(show IsOpen (Plasma w) from w.v.dom.oo).interior_eq]
      exact fun _ hx => hx.2
    change P t '' frontier (Plasma w) = _
    rw [Set.EqOn.image_eq ((h.outside t ht).mono y),image_id]
  have z := left_mem_Icc.mpr (hs.1.trans hs.2)
  exact (Homology.Outer.fixed_vacuum w.wall h.solution isPreconnected_Icc z u hs).2.2 Y g

theorem Joint.gap (h : Joint w D ρ σ T ε η k C U L P) (ht : t ∈ Icc (0:ℝ) 10) :
    let G := Dilation.back L ⁻¹' (w.W \ Plasma w)
    ∃ Y, Gap.Static G ((w.H+w.v.correction.Y) ∘ Dilation.back L) (P t) Y ∧
      Momentum L w.v w.W pulsePermeability 512696.52288 461426.870592 ρ σ (4/3)
        (Drift.paths P) t Y ∧
      (∀ᵐ y ∂volume.restrict G, Y y = (ideal w L P t y).1 ∧ (ideal w L P t y).2 = 0) := by
  classical
  intro G
  obtain ⟨R,a,m,rfl,_⟩ := h.reference
  have i : L⁻¹*t ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg (inv_nonneg.mpr a.le) ht.1,(inv_mul_le_iff₀ a).mpr (ht.2.trans h.interior.2.1)⟩
  obtain ⟨Y,g,f⟩ := m.solution.equations _ i
  have mw := w.wall.wall.op.measurableSet
  have md := mw.diff w.v.dom.oo.measurableSet
  refine ⟨Y ∘ Dilation.back L,Scale.vacuum a md g,Scale.momentum a mw f,?_⟩
  have u := (ae_restrict_iff' md).mp (gap_initial m i g)
  have q : QuasiMeasurePreserving (Dilation.back L) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero a.ne')
  have b : MeasurableSet G := md.preimage (show Measurable (Dilation.back L) by unfold Dilation.back; fun_prop)
  filter_upwards [ae_restrict_mem b,ae_restrict_of_ae (q.ae u)] with y hy e
  have l : Dilation.back L y ∉ core w.v.S w.v.w := hy.2
  have n : Dilation.back L y ∉ core w.v.R w.v.z := mt (@w.v.dom.nested _) l
  have j : Y (Dilation.back L y) = (w.H+w.v.correction.Y) (Dilation.back L y) := e hy
  rw [ideal,ite_eq_right (show Dilation.back L y ∉ Plasma w from l)]
  simp only [Function.comp_apply,equilibrium,TraceVacuum.field,TraceVacuum.pressure,
    piecewise_eq_of_notMem _ _ _ n,piecewise_eq_of_notMem _ _ _ l,j,and_self]

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
