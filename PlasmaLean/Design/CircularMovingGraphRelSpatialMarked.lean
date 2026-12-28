/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTransformLocal

/-! # One fixed pair of tori in the undisturbed plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open MeteredRun

variable {p : Poly} {u₁ u₂ : InteriorSeed p}

/-- Choose the two analytic magnetic surfaces before fixing the pulse scale
or the kinetic trajectory. The closed larger cell also lies in the core. -/
structure Marked (u₁ u₂ : InteriorSeed p) (B : Space → Space) (U : Set Space) where
  R : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  w : ℝ → ℝ → ℝ
  one : u₁.RealizedTorus B R z
  two : u₂.RealizedTorus B S w
  disjoint : Disjoint (range (torusMap R z)) (range (torusMap S w))
  first : range (torusMap R z) ⊆ U
  second : range (torusMap S w) ⊆ U
  nest : closure (core R z) ⊆ core S w
  land : range (torusMap R z) ⊆ core S w
  strict : core R z ⊂ core S w
  inside : closure (core S w) ⊆ U
  current : ∀ μ φ ψ : ℝ, 0 < μ → EmbeddedCurrentFreeTransform μ B
    {⟨R,z,u₁.ι,φ⟩,⟨S,w,u₂.ι,ψ⟩} 0 (1/3)

theorem marked {B : Space → Space} {U : Set Space} (h : u₁.PulsePair u₂ B U) :
    Nonempty (Marked u₁ u₂ B U) := by
  obtain ⟨R,z,S,w,d,e,u,k,b,n,j,r,I,q,_⟩ := h
  exact ⟨⟨R,z,S,w,d,e,u,k,b,n,j,r,I,q⟩⟩

/-- The open subset where the field is unaltered and the plasma has
its spatially homogeneous core distribution. -/
def quietCore (v : TraceVacuum l j A₀ B₀ D₀ E₀) (d : ℝ) :=
  (Dilation.back d ⁻¹' core v.R v.z) \ collar v d (SI.light*23)

theorem quiet_open (v : TraceVacuum l j A₀ B₀ D₀ E₀) {d : ℝ} (pd : 0 < d) :
    IsOpen (quietCore v d) :=
  (v.dom.oi.preimage (show Continuous (Dilation.back d) by unfold Dilation.back; fun_prop)).sdiff
    (collar_compact v pd _).isClosed

namespace Marked

variable (m : Marked u₁ u₂ (v.field H) (core v.R v.z))

def Clear (d : ℝ) : Prop :=
  range (torusMap (d • m.R) (d • m.z)) ⊆ quietCore v d ∧
  range (torusMap (d • m.S) (d • m.w)) ⊆ quietCore v d ∧
  closure ((fun x => d • x) '' core m.S m.w) ⊆ quietCore v d

theorem eventually_clear : ∀ᶠ d in atTop, m.Clear d := by
  have near {A : Set Space} (cp : IsCompact A) (sub : A ⊆ core v.R v.z) :
      ∀ᶠ d : ℝ in atTop, (fun x => d • x) '' A ⊆ quietCore v d := by
    filter_upwards [deep v cp sub (SI.light*23),eventually_gt_atTop 0] with d ok pd
    rw [congrFun (image_eq_preimage_of_inverse (inv_smul_smul₀ pd.ne')
      (smul_inv_smul₀ pd.ne')) A]
    exact fun _ h => ⟨sub h,ok h⟩
  have cp := v.dom.ci.of_isClosed_subset isClosed_closure (m.inside.trans subset_closure)
  filter_upwards [near m.one.emb.periodicTorus.isCompact_range_torusMap m.first,
    near m.two.emb.periodicTorus.isCompact_range_torusMap m.second,near cp m.inside,
    eventually_gt_atTop 0] with d a b c pd
  unfold Clear
  rw [range_dilate,range_dilate]
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero d pd.ne'
  exact ⟨a,b,(e.image_closure _).symm.subset.trans c⟩

end Marked

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
