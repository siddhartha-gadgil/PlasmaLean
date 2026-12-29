/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitInitial

/-! # A fixed momentum radius from the homogeneous SI spectra -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

/-- A momentum cutoff on the actual homogeneous phase measure,
independent of the unknown density outside the quiet region. -/
def Radius (x : Zone v.a c 1) (i : Fin 4) (P : ℝ) : Prop :=
  ∀ t ∈ I, ∀ᵐ p ∂Gross.phase x i t, ‖p‖ ≤ P

theorem radius_exists (x : Zone v.a c 1) (i : Fin 4) : ∃ P, 0 < P ∧ Radius x i P := by
  obtain ⟨P,h⟩ := (Gross.density_support x i).exists_bound_of_continuousOn
    (f:=fun z => z.2) continuous_snd.continuousOn
  refine ⟨max 1 P,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t _
  rw [Gross.phase]
  apply (ae_withDensity_iff
    (((Gross.density_cont x i).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal)).mpr
  filter_upwards with p a
  apply (h (t,p) _).trans (le_max_right _ _)
  apply subset_tsupport
  exact fun e => a (by change Gross.density x i (t,p) = 0 at e; simp [e])

def zoneCap (k : Collar B) (ℓ P : ℝ) : Set Gross.Tree.Kinetic.State :=
  {s | ℓ⁻¹ • s.2.1 ∈ k.Ω → ‖s.2.2‖ ≤ P}

theorem closed_zone (k : Collar B) (ℓ P : ℝ) : IsClosed (zoneCap k ℓ P) := by
  apply isOpen_compl_iff.mp
  have e : (zoneCap k ℓ P)ᶜ =
      {s : Gross.Tree.Kinetic.State | ℓ⁻¹ • s.2.1 ∈ k.Ω} ∩ {s | P < ‖s.2.2‖} := by
    ext s
    simp [zoneCap]
  rw [e]
  have a : Continuous (fun s : Gross.Tree.Kinetic.State => ℓ⁻¹ • s.2.1) :=
    continuous_snd.fst.const_smul ℓ⁻¹
  have b : Continuous (fun s : Gross.Tree.Kinetic.State => ‖s.2.2‖) := continuous_snd.snd.norm
  exact (k.domain.preimage a).inter (isOpen_lt continuous_const b)

theorem inside_zone (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) {p : Space}
    (h : (SI.light*Λ)⁻¹ • p ∈ k.Ω) : p ∈ protectedSI v W w Λ := by
  apply o
  change Dilation.back Λ (Spatial.back p) ∈ k.Ω
  rw [CompleteRun.scale_back]
  exact h

theorem sample_cap (h : d.Preserved y r.cells)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (m : Radius x i P) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ s ∂Gross.Tree.Kinetic.sample D r.system i t, s ∈ zoneCap k (SI.light*Λ) P := by
  let Z := zoneCap k (SI.light*Λ) P
  let f := Zᶜ.indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞)
  have j : MeasurableSet Zᶜ := (closed_zone k _ _).measurableSet.compl
  have a := Crossing.snapshot r.system i D t (f:=f) (measurable_const.indicator j)
  unfold f at a
  rw [lintegral_indicator_one j] at a
  apply ae_iff.mpr
  refine a.trans ?_
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards with z
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  by_cases g : (SI.light*Λ)⁻¹ • z ∈ k.Ω
  · rw [r.phase_quiet h ht (inside_zone o g)]
    filter_upwards [m t ht] with p j
    have a : (t,z,p) ∉ Zᶜ := fun u => u (fun _ => j)
    exact Set.indicator_of_notMem a _
  filter_upwards with p
  have a : (t,z,p) ∉ Zᶜ := fun u => u (fun j => False.elim (g j))
  exact Set.indicator_of_notMem a _

theorem active_cap (h : d.Preserved y r.cells)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (m : Radius x i P) (g : Gross.Tree.Kinetic.Process D r.system i R) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂R, t ∈ Icc (z first).1 (z last).1 → travel z t ∈ zoneCap k (SI.light*Λ) P := by
  have a := sample_cap (D:=D) h o m ht
  rw [← g.active t ht] at a
  have j : Measurable (fun z => travel z t) := recovered_meas.comp measurable_prodMk_right
  have q := (closed_zone k (SI.light*Λ) P).measurableSet
  exact (ae_restrict_iff (q.preimage j)).mp ((ae_map_iff j.aemeasurable q).mp a)

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
