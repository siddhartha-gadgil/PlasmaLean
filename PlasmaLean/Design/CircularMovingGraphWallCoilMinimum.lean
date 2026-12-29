/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallVariationFamily
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedTrial
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCoercive

/-! # A common finite winding, embedded tori, energy minimum and linear ideal evolution -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

/-- The same local energy minimum and evolution are available at a
single conducting wall for the actual corrected field. The finite
comparison permits independent mass and flux changes in the specified
trial class, at every adiabatic exponent greater than one. -/
def IdealMinimum (μ p q b : ℝ) : CoilRequirement := fun v H =>
  ∃ i o U V D W Ψ C, ∃ d : WallData v H μ p q b i o U V D W Ψ C,
    PlasmaBeta μ p q v H ∧ WallLinear.Dynamic d ∧
    (∀ f g X Y, PlasmaMotion i o Ψ f g X Y →
      ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ μ p q f g X Y T Φ) ∧
    Coercive v H μ p q i o Ψ W C ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ f g : Label,
      FiniteLift.Regular f → FiniteLift.Regular g → Reduced.distance f g ≤ δ →
      ∃ X Φ, Motion i o Ψ W f g X Φ ∧ Size X 1 ∧ Size X ε ∧
        WallPath.Nonlinear.TrialBound v H X μ p q W f g i o C

/-- A statement independent of any kinetic pulse, supplied scattering
rates, dilation of the vessel, or a smallness assumption on the
difference of the two positive pressures. The winding locations are
fixed before selecting a sufficiently small positive thickness. -/
theorem coil_wall_minimum (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (l : ℝ) (P : Poly) (u₁ u₂ : InteriorSeed P) (K : Set Space), 0 < l ∧ IsCompact K ∧
    ∃ (N : ℕ) (m : Fin N → Mount), 0 < N ∧ (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ∃ amps : Fin N → ℝ,
        let J := totalCurrent m ρ amps
        let H := volumeField μ J
        let O := ⋃ i, (m i).tube ρ
        0 < volume (Function.support J) ∧
        ∃ (j : Jet K 0) (A B D F : AnglePoint → Space) (v : TraceVacuum l j A B D F),
          let X := v.field H
          let U := core v.R v.z
          j = jet K 0 H ∧ SpatialFamily m ρ μ amps K (v.pressure p q) X ∧
          Stress.Equilibrium Oᶜ μ (v.pressure p q) X ∧
          (∀ φ, |meridional (torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ) ∧
          ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y) ∧
          VacuumField U X ∧ IdealMinimum μ p q b v H ∧
          ∃ R z S w, u₁.RealizedTorus X R z ∧ u₂.RealizedTorus X S w ∧
            Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
            range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
            closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
            core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
            ∀ φ ψ : ℝ, EmbeddedCurrentFreeTransform μ X
              {⟨R,z,u₁.ι,φ⟩,⟨S,w,u₂.ι,ψ⟩} 0 (1/3) := by
  obtain ⟨l,P,x,y,K,pl,_,_,c,_,_,_,_,_,_,N,m,loops,f⟩ :=
    coil_wall_variation μ p q τ b hp pq qh pt pb
  obtain ⟨_,_,_,pos,_⟩ := f.exists
  refine ⟨l,P,x,y,K,pl,c,N,m,pos,loops,?_⟩
  filter_upwards [f] with ρ a
  obtain ⟨amps,d,_,s,j,A,B,D,F,v,e,_,_,_,_,_,_,_,eq,inner,outer,_,_,pair,_,vac,_,geo,
    i,o,U,V,E,W,Ψ,C,w,β,dyn,var⟩ := a
  refine ⟨d,amps,s,j,A,B,D,F,v,e,geo,eq,inner,outer,vac,
    ⟨i,o,U,V,E,W,Ψ,C,w,β,dyn,var,coercive w hp.le (qh.trans pq).le qh.le,
      fun _ pe => Reduced.trial_charts w hp.le (qh.trans pq).le qh.le pe⟩,?_⟩
  obtain ⟨R,z,S,u,j₁,j₂,r,a₁,a₂,n,v₁,k,m₁,g,_⟩ := pair
  exact ⟨R,z,S,u,j₁,j₂,r,a₁,a₂,n,v₁,k,m₁,fun φ ψ => g μ φ ψ hp⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
