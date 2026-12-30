/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedInterior

/-! # A single pulse with the prescribed smooth launch, transform and pressure -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem B_lines (q : ToriClear v W w Λ) (t : ℝ) :
    Lines (d.B t) (expand Λ (core v.pair.R v.pair.z)) ∧
    Lines (d.B t) (expand Λ (core v.pair.S v.pair.w)) := by
  obtain ⟨_,_,_,_,_,_,_,i,j⟩ := v.confinement
  have vac := d.B_vacuum inter_subset_right (d.inner_vacuum t)
  have op := vac.isOpen
  have cd := vac.contDiffOn.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have tr := d.B_transform q t 1 0 0 one_pos
  refine ⟨lines_dilate d.length op cd i.compact ?_ q.first (ι:=v.u₁.ι) ?_,
    lines_dilate d.length op cd j.compact q.inner q.second (ι:=v.u₂.ι) ?_⟩
  · exact fun _ k => q.inner (subset_closure (v.pair.nest k))
  · exact (tr.torus _ (Or.inl rfl)).1
  · exact (tr.torus _ (Or.inr rfl)).1


/-- The complete quiet-region conclusion. All measurements, local
work inequalities and frozen-time integral curves are for this one
pointwise representation of the same weak solution. -/
structure Preserved (y : Zone v.a c 0.9) (f : ℝ → Space → Cell) : Prop where
  clear : ToriClear v W w Λ
  trace : d.evolution.Traced f
  law : ∀ t ∈ Icc (0:ℝ) 10, d.state t =ᵐ[volume]
    forced (field v d.width d.length) (fun s => -d.evolution.J s) t
  launch : d.E 0 = 0 ∧ d.B 0 = LaunchStress.magnetic v w Λ ∧ Continuous (f 0) ∧
    ∀ a, ⇑(f 0 a) =ᵐ[Species.μ] fun p => Matched.launch x e (J.state w Λ (S (w/Λ))) (a,p)
  cells : ∀ t ∈ Icc (0:ℝ) 10, EqOn (f t) (unmixed x y Λ t) (shield v W w Λ)
  still : ∀ t ∈ Icc (0:ℝ) 10, EqOn (d.E t) 0 (shield v W w Λ) ∧
    EqOn (d.B t) (v.v.field v.H ∘ Dilation.back Λ) (shield v W w Λ)
  vacuum : ∀ t ∈ Icc (0:ℝ) 10, VacuumField (shieldVessel v W w Λ) (d.B t)
  transform : ∀ t ∈ Icc (0:ℝ) 10, ∀ μ φ ψ : ℝ, 0 < μ →
    EmbeddedCurrentFreeTransform μ (d.B t)
      {⟨Λ • v.pair.R,Λ • v.pair.z,v.u₁.ι,φ⟩,⟨Λ • v.pair.S,Λ • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3)
  lines : ∀ t ∈ Icc (0:ℝ) 10,
    Lines (d.B t) (expand Λ (core v.pair.R v.pair.z)) ∧
    Lines (d.B t) (expand Λ (core v.pair.S v.pair.w))
  inner : ∀ t ∈ Icc (0:ℝ) 10, Interior (shieldInner v W w Λ) 512696.52288 (d.E t) (d.B t) (f t)
  middle : ∀ t ∈ Icc (0:ℝ) 10, Interior (shieldMiddle v W w Λ) 461426.870592 (d.E t) (d.B t) (f t)

theorem preserved (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) (q : ToriClear v W w Λ) :
    d.Preserved y (d.cells y z) := by
  refine ⟨q,d.cells_traced cover g sg,fun _ ht => d.state_ae cover g sg ht,
    ⟨d.state_initial.1,d.state_initial.2,?_,d.launched y z⟩,
    fun _ ht _ h => d.cells_off cover g sg ht h,
    fun t _ => ⟨d.E_off t,(d.B_off t).trans (d.unchanged t)⟩,
    fun t _ => d.B_vacuum inter_subset_right (d.vessel_vacuum t),
    fun t _ => d.B_transform q t,fun t _ => d.B_lines q t,
    fun _ ht => d.inner_stable cover g sg ht,fun _ ht => d.middle_stable cover g sg ht⟩
  rw [d.cells_initial]
  exact d.origin_continuous

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
