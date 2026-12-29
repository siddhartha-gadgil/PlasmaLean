/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonMarked

/-! # Whole-vessel comparison for any reference device with its own measured plan -/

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

open Rel.Kernel

variable {x : Zone w.a c 1} {y : Zone w.a c 0.9} {v U : ℝ} {α : Fin 6 → ℝ}

def Measured (w : Device τ b) {c : ℝ} (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (perm : ℝ) (α : Fin 6 → ℝ) (Λ E₀ B₀ Z F U : ℝ) (P : ℝ → Space ≃ₜ Space) :=
  ∃ (p : Parameters) (P₀ R N Q l M : ℝ) (s : Sensors) (B : Set Space) (lo hi : ℝ),
    p.c = c ∧ p.q = 0.01 ∧ Q < l ∧
    ∃ q : PulsePlan x y (Inner w) (Plasma w) w.W B lo hi M Λ, w.markedCuts Λ q.E q.U ∧
    ∀ draw : ℝ≥0, ∃ o : Observation q.U (Dilation.back (SI.light*Λ) ⁻¹' w.W) 10 perm
      (MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ),
    ∃ r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ,
      w.Record q o draw E₀ B₀ Z F r ∧
      Compared r P (2*(B₀ + ‖magneticUnit perm‖^2*U)) (2*(Z+U))

theorem select (op : w.Operating x y perm w.markedCuts)
    (ha : ∀ i, 0 ≤ α i) :
    ∃ E₀ B₀ Z F : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Z ∧ 0 ≤ F ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {T ε η k C U ρ σ D P}, Joint w D ρ σ T ε η k C U (SI.light*Λ) P →
        Measured w x y perm α Λ E₀ B₀ Z F U P := by
  obtain ⟨B,_,_,lo,hi,_,_,p,P₀,R,N,Q,_,hc,hq,_,_,_,_,_,u,f⟩ := op
  obtain ⟨l,ql,M,E₀,B₀,Z,F,e,j,z,b,test⟩ := (f α ha).exists
  let S := max l (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  refine ⟨E₀,B₀,Z,F,e,j,z,b,?_⟩
  filter_upwards [test S (le_max_left _ _) sf] with Λ h T ε η k C U ρ σ D P g
  obtain ⟨_,_,_,⟨r⟩,_,plan,good,v⟩ := h
  refine ⟨p,P₀,R,N,Q,l,M,Sensors.radial _ u S sf,B,lo,hi,hc,hq,ql,plan,good,?_⟩
  intro draw
  obtain ⟨o,d⟩ := v draw
  obtain ⟨r',_,_,a⟩ := d r
  exact ⟨o,r',a,g.compare a.electromagnetic a.pressure⟩

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
