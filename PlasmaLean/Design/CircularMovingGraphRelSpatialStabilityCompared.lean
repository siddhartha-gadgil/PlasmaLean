/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFusing
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostCells

/-! # Local launch comparison against the actual trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Rel.Transfer PhotonCost

/-- Pointwise control on a whole momentum cell. -/
def Compared (δ : ℝ) (v w : Cell) :=
  ∀ᵐ y ∂Species.μ, w y ∈ Icc ((1-δ)*v y) ((1+δ)*v y)

/-- Each traced launch is controlled against the corresponding
unperturbed inventory and is empty in the exterior. -/
theorem compared (tr : Traced r u) :
    ∀ᵐ z, (z ∈ scaledInner v Λ → Compared tol ((inventory x).cell 0) (u 0 z)) ∧
      (z ∉ scaledInner v Λ → z ∈ scaledOuter v Λ →
        Compared tol ((inventory y).cell 0) (u 0 z)) ∧
      (z ∉ scaledOuter v Λ → u 0 z = 0) := by
  have b := (r.run 0).nominal
  have a : ∀ᵐ z ∂ν, (r.run 0).w z ∈
      Icc ((1-tol)*(r.run 0).base z) ((1+tol)*(r.run 0).base z) := by
    filter_upwards [(r.run 0).relative,b.1.1.box] with z h i
    have l := abs_le.mp h.1
    rw [abs_of_nonneg i.1] at l
    constructor <;> linarith only [l.1,l.2]
  filter_upwards [Every.launch_eq tr,RelFiber.curry_ae ENNReal.one_ne_top (r.run 0).w,
    Measure.ae_ae_of_ae_prod b.2.1,Measure.ae_ae_of_ae_prod a] with z l k j h
  rw [l]
  change ⇑(atPoint (r.run 0).w z) =ᵐ[Species.μ] fun y => (r.run 0).w (z,y) at k
  refine ⟨fun d => ?_,fun e₀ d => ?_,fun d => ?_⟩
  · rw [Column.Inventory.initial _ e (by norm_num)]
    filter_upwards [k,j,h,seedCell_ae (initialSeed x e 1 (by norm_num))] with y a b c f
    rw [a,f]
    rw [b.1 d] at c
    exact c
  · rw [Column.Inventory.initial _ e (by norm_num)]
    filter_upwards [k,j,h,seedCell_ae (initialSeed y e 0.9 (by norm_num))] with z a b c f
    rw [a,f]
    rw [b.2.1 ⟨d,e₀⟩] at c
    simpa only [one_mul,initialSeed] using c
  apply Lp.ext
  filter_upwards [k,j,h,Lp.coeFn_zero ℝ 1 Species.μ] with y a b c f
  rw [a,f]
  simpa only [b.2.2 d,mul_zero,Pi.zero_apply,Icc_self,mem_singleton_iff] using c

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
