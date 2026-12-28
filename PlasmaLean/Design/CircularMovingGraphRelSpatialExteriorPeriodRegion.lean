/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriodHomotopy

/-! # A fixed band inside the exterior vacuum for all sufficiently large dilations -/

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

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
namespace ExteriorPeriod

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}

/-- The open part of the physical vessel strictly exterior to the launch
body and outside the closed causal collar of both interfaces. -/
def region (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space) (d : ℝ) :=
  (Dilation.back d ⁻¹' (W \ closure (core v.S v.w))) ∩
    (MeteredRun.collar v d (SI.light*23))ᶜ

theorem region_open (v : TraceVacuum l j A₀ B₀ D₀ E₀)
    (op : IsOpen W) {d : ℝ} (pd : 0 < d) : IsOpen (region v W d) := by
  have c : Continuous (Dilation.back d) := by unfold Dilation.back; fun_prop
  exact ((op.sdiff isClosed_closure).preimage c).inter
    (collar_compact v pd _).isClosed.isOpen_compl

theorem region_exterior (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space)
    {d : ℝ} (pd : 0 < d) :
    region v W d ⊆ (Dilation.back d ⁻¹' W) \ closure (Dilation.back d ⁻¹' core v.S v.w) := by
  rw [closure_scale pd]
  exact fun _ h => h.1

private theorem away (v : TraceVacuum l j A₀ B₀ D₀ E₀) {T : Set Space}
    (cp : IsCompact T) (sub : T ⊆ (closure (core v.S v.w))ᶜ) (R : ℝ) :
    ∀ᶠ d : ℝ in atTop, Dilation.back d ⁻¹' T ⊆ (MeteredRun.collar v d R)ᶜ := by
  let Z := frontier (core v.R v.z) ∪ frontier (core v.S v.w)
  have kc : IsCompact Z :=
    (v.dom.ci.of_isClosed_subset isClosed_frontier frontier_subset_closure).union
      (v.dom.co.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have join : Z ⊆ Tᶜ := by
    intro z hz h
    apply sub h
    rcases hz with h₁|h₂
    · exact closure_mono v.dom.nested (frontier_subset_closure h₁)
    exact frontier_subset_closure h₂
  obtain ⟨u,pu,free⟩ := kc.exists_cthickening_subset_open cp.isClosed.isOpen_compl join
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (R/u)] with d pd hd
  have le : R ≤ d*u := (div_le_iff₀ pu).mp hd
  intro z hz bad
  rw [MeteredRun.collar,frontier_scale pd,frontier_scale pd,← preimage_union] at bad
  have m := cthickening_mono le _ bad
  rw [Operation.closed_scale pd] at m
  exact free m hz

/-- One fixed interval of positive reference offsets works at all sufficiently
large dilations. No dependence on the kinetic trajectory or measuring plan. -/
def Clear (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space)
    (o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ d : ℝ) : Prop :=
  ∀ r ∈ Icc (δ/2) δ, ∀ q, (d • offset o Ψ r) q ∈ region v W d

theorem Strip.eventually_clear (h : Strip v W o Ψ δ) (g : RegularMove Ψ) :
    ∀ᶠ Λ : ℝ in atTop, Clear v W o Ψ δ (SI.light*Λ) := by
  have ev := away v (band_compact g o δ) (fun _ e => (h.band_exterior e).2) (SI.light*23)
  filter_upwards [(tendsto_id.const_mul_atTop light_pos).eventually ev,
    eventually_gt_atTop 0] with Λ a pl
  intro r hr q
  have mem : Dilation.back (SI.light*Λ) (((SI.light*Λ) • offset o Ψ r) q) ∈ band o Ψ δ := by
    rw [Pi.smul_apply,Dilation.back,inv_smul_smul₀ (mul_pos light_pos pl).ne']
    exact mem_band _ _ hr _
  exact ⟨h.band_exterior mem,a mem⟩

/-- The displaced physical torus is a homeomorphic image of the original
one, with the same angular marking, enclosing its entire closed body. -/
def EnclosesAt (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space)
    (d : ℝ) (J : AnglePoint → Space) : Prop :=
  let A := Dilation.back d ⁻¹' core v.S v.w
  let V := Dilation.back d ⁻¹' W
  ∃ Φ : Space ≃ₜ Space, EqOn Φ id Vᶜ ∧
    (∀ q, Φ ((d • torusMap v.S v.w) q) = J q) ∧
    closure A ⊆ Φ '' A ∧ Φ '' closure A ⊆ V

theorem Encloses.scale {J : AnglePoint → Space} {d : ℝ}
    (h : Encloses v W J) (pd : 0 < d) : EnclosesAt v W d (d • J) := by
  obtain ⟨F,fix,face,inside,within⟩ := h
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero d pd.ne'
  let Φ := e.symm.trans (F.trans e)
  have carry (z : Space) : Φ (d • z) = d • F z := by
    change Φ (e z) = e (F z)
    simp [Φ]
  have back (z : Space) : Φ z = d • F (Dilation.back d z) := rfl
  refine ⟨Φ,?_,fun q => (carry _).trans (congrArg (d • ·) (face q)),?_,?_⟩
  · intro z hz
    have a : F (Dilation.back d z) = Dilation.back d z := fix hz
    rw [back,a,Dilation.back,smul_inv_smul₀ pd.ne']
    rfl
  · intro z hz
    rw [closure_scale pd] at hz
    obtain ⟨u,hu,eq⟩ := inside hz
    refine ⟨d • u,?_,?_⟩
    · rw [mem_preimage,Dilation.back,inv_smul_smul₀ pd.ne']
      exact hu
    rw [carry,eq,Dilation.back,smul_inv_smul₀ pd.ne']
  rintro _ ⟨z,hz,rfl⟩
  rw [closure_scale pd] at hz
  rw [mem_preimage,back,Dilation.back,inv_smul_smul₀ pd.ne']
  exact within ⟨_,hz,rfl⟩

end ExteriorPeriod
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
