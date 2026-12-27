/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSITest
public import PlasmaLean.Design.CircularMovingGraphRelStationaryEnergy

/-! # One pressure-matched coil and wall for the kinetic pulse reduction -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel


/-- Replace a derived property without changing the coil, the equilibrium,
the current tolerance or any of the simultaneous witnesses. -/
theorem WeakCoilFamily.mono {μ p q τ : ℝ} {r s : CoilRequirement}
    (h : WeakCoilFamily μ p q τ r)
    (d : ∀ {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
      (v : TraceVacuum l j A B D E) (H : Space → Space), r v H → s v H) :
    WeakCoilFamily μ p q τ s := by
  obtain ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,f⟩ := h
  refine ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,?_⟩
  filter_upwards [f] with ρ a
  obtain ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,g⟩ := a
  exact ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,d v _ g⟩

/-- Both radial comparisons evolve under the six weak equations. -/
def Homogeneous {a : Preparation} {c N : ℝ} (z : Zone a c N) : Prop :=
  z.Performance ∧ ∀ (q : ℝ) (B : ℝ → Space) (d tr fast slow electron : Scattering),
  HomogeneousEquation z.deuterons Rel.Collision.D q B d z.deuteronSource ∧
    HomogeneousEquation z.tritons Rel.Collision.T q B tr z.tritonSource ∧
    HomogeneousEquation z.helium Rel.Collision.A (2*q) B fast z.fastSource ∧
    HomogeneousEquation z.slow Rel.Collision.A (2*q) B slow z.slowSource ∧
    HomogeneousEquation z.electronFlow (Rel.restEnergy Bosch.electron) (-q) B electron
      z.electronSource ∧
    HomogeneousEquation z.neutral Rel.Collision.N 0 B Scattering.none z.neutralSource

def KineticWall (a : Preparation) (μ b : ℝ) : CoilRequirement :=
  fun v H =>
    ∃ i o U V D W Ψ C, ∃ d : WallData v H μ 512696.52288 461426.870592 b i o U V D W Ψ C,
    PlasmaBeta μ 512696.52288 461426.870592 v H ∧ WallLinear.Dynamic d ∧
    (∀ f g X Y, PlasmaMotion i o Ψ f g X Y → ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ μ 512696.52288 461426.870592 f g X Y T Φ) ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9), Reacting x y μ v H ∧
      ∀ R, 0 ≤ R → Cuts.SI.KineticTest x y (core v.R v.z) (core v.S v.w) W R

/-- The pressure, current, ideal wall and measurement assertions are
simultaneous. Only the homogeneous solutions are constructed here. The
spatial part uses any family of solutions satisfying Input.Valid. -/
theorem coil_kinetic (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (KineticWall a μ b) := by
  obtain ⟨a,ha,h,q⟩ := coil_reacting μ τ b hp pt pb
  refine ⟨a,ha,?_,q.mono ?_⟩
  · intro c hc
    obtain ⟨x,y,w,v⟩ := h c hc
    exact ⟨x,y,⟨w,x.vlasov⟩,v,y.vlasov⟩
  intro K l j A B D E v H m
  obtain ⟨i,o,U,V,X,W,Ψ,C,d,β,y,t,g⟩ := m
  refine ⟨i,o,U,V,X,W,Ψ,C,d,β,y,t,?_⟩
  intro c z w
  exact ⟨(g z w).1,fun R hR => Cuts.SI.test ((g z w).2 R hR) d.wall.op⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
