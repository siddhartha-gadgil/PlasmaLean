/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialUndisturbed

/-! # Locality of the current and transform checks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField

/-- Both the rotation constraint and Ampère integral are local to the
specified embedded surfaces. Open neighborhoods also transfer continuity. -/
theorem transform_local {μ I ι : ℝ} {B F : Space → Space} {S : Set SurfaceData}
    (h : EmbeddedCurrentFreeTransform μ B S I ι)
    (eq : ∀ s ∈ S, ∀ z, B =ᶠ[𝓝 (torusMap s.R s.z z)] F) :
    EmbeddedCurrentFreeTransform μ F S I ι := by
  refine ⟨⟨h.mu0_pos,h.nonempty,h.iotaMin_pos,?_,h.loop_R,h.loop_z,?_,?_,h.iota_ge⟩,
    h.embedded⟩
  · intro s hs
    obtain ⟨k,a⟩ := h.torus s hs
    refine ⟨{k with flow := ?_},a⟩
    intro θ φ
    obtain ⟨c,d⟩ := k.flow θ φ
    refine ⟨c,?_⟩
    change HasDerivAt _ (c • F (torusMap s.R s.z (θ,φ))) 0
    rw [← (eq s hs (θ,φ)).self_of_nhds]
    exact d
  · intro s hs θ
    exact (h.field_continuous s hs θ).congr (eq s hs (θ,s.φ₀))
  intro s hs
  have a (θ : ℝ) : F (poloidalLoop s.R s.z s.φ₀ θ) = B (poloidalLoop s.R s.z s.φ₀ θ) :=
    (eq s hs (θ,s.φ₀)).self_of_nhds.symm
  have k := h.current_le s hs
  simp only [SurfaceData.current,loopCurrent,poloidalCirculation,lineIntegral,a] at k ⊢
  exact k

namespace MeteredRun

/-- A reference compact set in the open core is separated from both sheets
by a positive margin. Dilation eventually puts the whole set, including its
null subsets, outside the full ten-second causal collar. -/
theorem deep (v : TraceVacuum l j A₀ B₀ D₀ E₀) {T : Set Space}
    (cp : IsCompact T) (sub : T ⊆ core v.R v.z) (R : ℝ) :
    ∀ᶠ d : ℝ in atTop,
      Dilation.back d ⁻¹' T ⊆ (collar v d R)ᶜ := by
  let Z := frontier (core v.R v.z) ∪ frontier (core v.S v.w)
  have kc : IsCompact Z :=
    (v.dom.ci.of_isClosed_subset isClosed_frontier frontier_subset_closure).union
      (v.dom.co.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have join : Z ⊆ Tᶜ := by
    intro z hz h
    rcases hz with h₁|h₂
    · rw [v.dom.oi.frontier_eq] at h₁
      exact h₁.2 (sub h)
    rw [v.dom.oo.frontier_eq] at h₂
    exact h₂.2 (v.dom.nested (sub h))
  obtain ⟨δ,pδ,free⟩ := kc.exists_cthickening_subset_open cp.isClosed.isOpen_compl join
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (R/δ)] with d pd hd
  have le : R ≤ d*δ := (div_le_iff₀ pδ).mp hd
  intro z hz bad
  rw [collar,frontier_scale pd,frontier_scale pd,← preimage_union] at bad
  have u := cthickening_mono le _ bad
  rw [Operation.closed_scale pd] at u
  exact free u hz

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- Pointwise equality on open neighborhoods, hence also equality of the
derivatives wherever the launch field is smooth. -/
theorem Undisturbed.near (d : r.Undisturbed) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) {z : Space}
    (hz : z ∉ collar v (SI.light*Λ) (SI.light*23)) :
    (0 : Space → Space) =ᶠ[𝓝 z] r.system.E t ∧
    r.system.B 0 =ᶠ[𝓝 z] r.system.B t := by
  have n := ((collar_compact v (mul_pos light_pos pl) (SI.light*23)).isClosed.isOpen_compl.mem_nhds hz)
  rw [d.1.2]
  constructor
  · filter_upwards [n] with u hu
    exact (d.2 t ht u hu).1.symm
  filter_upwards [n] with u hu
  exact (d.2 t ht u hu).2.symm

end MeteredRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
