/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionIsometry
public import PlasmaLean.Design.CircularMovingGraphWallBeta
public import PlasmaLean.Design.CircularMovingGraphWallVariation

/-! # Physical variations, positive beta, dynamics and the retained pulse for the selected winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

/-- One wall and one corrected winding for all positive plasma mass densities
and adiabatic exponents, with both signs of time. -/
def VariationalWall (μ p q b : ℝ) : CoilRequirement := fun v H =>
  ∃ i o U V D W Ψ C, ∃ d : WallData v H μ p q b i o U V D W Ψ C, PlasmaBeta μ p q v H ∧
    WallLinear.Dynamic d ∧ ∀ f g X Y, PlasmaMotion i o Ψ f g X Y →
      ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ μ p q f g X Y T Φ

theorem variational_wall_choice {μ p q b : ℝ} (hp : 0 < μ) (pp : q < p) (pq : 0 < q)
    (pb : 0 < b) :
    ∃ C : CurvedFace → CurvedFace → ℝ → Prop, ByNarrowing C ∧
      ByTracing μ p q C (VariationalWall μ p q b) := by
  obtain ⟨C,hc,hd⟩ := stable_wall_choice hp (pq.trans pp).le pq.le pb
  refine ⟨C,hc,?_⟩
  intro i o l U V D K pl r c cp inside
  obtain ⟨E,near,ok⟩ := hd pl r c cp inside
  refine ⟨E,near,?_⟩
  intro j x y A B G F v H e xi yo pr
  obtain ⟨a,b,S,L,M,W,Ψ,J,d⟩ := ok v H e xi yo pr
  exact ⟨a,b,S,L,M,W,Ψ,J,d,d.pressure.positiveVolumeBeta hp pp pq,
    WallLinear.dynamic d hp (pq.trans pp) pq,
    fun _ _ _ _ => WallPath.physical_variation d hp⟩

theorem coil_wall_variation (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily μ p q τ (VariationalWall μ p q b) := by
  obtain ⟨C,hc,hd⟩ := variational_wall_choice hp pq qh pb
  exact coil_weak_select μ p q τ hp pq qh pt hc hd

/-- The beta, physical second variation and energy flow use the winding
and pressures of the two retained-ash burn regions. -/
theorem coil_wall_variation_retained (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WithRetention μ τ (VariationalWall μ 480652.9902 432587.69118 b) := by
  obtain ⟨C,hc,hd⟩ := variational_wall_choice hp (p := 480652.9902) (q := 432587.69118)
    (by norm_num) (by norm_num) pb
  exact coil_retained_select μ τ hp pt hc hd

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
