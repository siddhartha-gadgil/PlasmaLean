/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakAngular

/-! # Sharp measured witnesses with possible inactive scattering coefficients -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)


open Conduction Conduction.PlanarResponse.Opening

open Stability.Peak


/-- Both the aperture and flux tests are retained. Pointwise conclusions
for the narrowing detector hold for every offset when the five charged
species scatter and almost everywhere for arbitrary nonnegative rates. -/
def RateWitnesses (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε θ width ξ γ : ℝ) (α : Fin 6 → ℝ)
    (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (Λ minD e b' z f η σ X A : ℝ) : Prop :=
  0 < Λ ∧ minD < SI.light*Λ ∧
  ∃ (C : ℝ) (B : Set Space)
    (lo hi E₀ B₀ Z F : ℝ), P.c = c ∧ P.q = 0.01 ∧ Q < L ∧
    A = physical (chargeUnit ε) P₀ Q X ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < b' ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
  ∃ plan : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
    d.markedCuts Λ plan.E plan.U ∧
  ∃ (B' : Set Space) (l u : ℝ), Nonempty (Stability.Survey d.v d.W B' l u Λ) ∧
  ∃ w u₀, Initialized d.v d.H x y (chargeUnit ε) 1 P.A P₀ R Λ w u₀ ∧
    Stability.CollarLaunch d.v x y (chargeUnit ε) Λ 0 w w ∧
    (∀ a ∈ Ioc (0:ℝ) σ, ∃ w' : Total, w' ≠ w ∧
      Stability.CollarLaunch d.v x y (chargeUnit ε) Λ a w w') ∧
    ∀ {a : ℝ} {w' : Total}, a ∈ Icc (0:ℝ) σ →
      Stability.CollarLaunch d.v x y (chargeUnit ε) Λ a w w' →
    ∃ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ a,
      (∀ n, (r.run.run n).w = w') ∧
      Sections.RateReadings r width ξ γ X ∧
      d.Marked plan E₀ B₀ Z F r ∧
      Stability.SurveyLog r B' l u θ d.sharp ∧
      (∀ t ∈ Icc (0:ℝ) 10,
        |Stability.released d.v Λ d.a.p P r.cells t - Stability.target d.v x y t| < η) ∧
      Stability.Absorbed Λ r.cells (Stability.released d.v Λ d.a.p P r.cells 10)


theorem RateWitnesses.charged {d : Device τ b} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {θ width ξ γ Λ minD e b' z f η σ X A : ℝ} {α : Fin 6 → ℝ}
    {P : Parameters} {P₀ R N Q L : ℝ} {s : Sensors}
    (h : d.RateWitnesses x y ε θ width ξ γ α P P₀ R N Q L s Λ minD e b' z f η σ X A)
    (active : ∀ i, i ≠ 5 → 0 < α i) :
    d.PresetWitnesses x y ε θ width ξ γ α P P₀ R N Q L s Λ minD e b' z f η σ X A := by
  obtain ⟨pl,gt,C,B,i,j,E₀,B₀,Z,F,hc,hq,ql,rfl,a,b,z,f,p,marks,B',lo,hi,q,w,u₀,
    init,unchanged,changed,run⟩ := h
  refine ⟨pl,gt,C,B,i,j,E₀,B₀,Z,F,hc,hq,ql,rfl,a,b,z,f,p,marks,B',lo,hi,q,w,u₀,
    init,unchanged,changed,?_⟩
  intro amp w' lim data
  obtain ⟨r,l,⟨wk,supp,all,_,point⟩,mark,rest⟩ := run lim data
  exact ⟨r,l,wk,supp,mark,all,point active,rest⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
