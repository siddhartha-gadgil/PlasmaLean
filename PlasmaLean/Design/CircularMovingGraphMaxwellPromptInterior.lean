/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptProjection
public import PlasmaLean.Design.CircularMovingGraphRelHeatSI

/-! # Early support and physical field readings at a fixed vessel -/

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

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
open scoped RealInnerProductSpace
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)

include wall in
theorem early_support (pl : 0 < Λ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc (0:ℝ) 10 ∧
      cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) ⊆ Dilation.back Λ ⁻¹' W := by
  obtain ⟨h,ph,d⟩ := v.dom.co.exists_cthickening_subset_open wall.wall.op wall.gap
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (mul_pos pl ph)),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 10))]
    with t tp b a
  refine ⟨⟨le_of_lt tp,a.le⟩,?_⟩
  apply Subset.trans _ (preimage_mono d)
  rw [← Operation.closed_scale pl]
  exact cthickening_mono b.le _

include wall in
theorem read_difference (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (sub : cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) ⊆ Dilation.back Λ ⁻¹' W) :
    let T := (r.run.run 0).u₀
    let Y := forced T (fun s => -r.run.J s) t
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    ∀ᵐ z ∂volume,
      D.indicator (r.system.E t) z = electricUnit ε • readE (Y (Spatial.back z)) ∧
      D.indicator (fun y => r.system.B t y - r.system.B 0 y) z =
        magneticUnit ε • readB ((Y - T) (Spatial.back z)) := by
  classical
  intro T Y D
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [m.ae (r.run.exterior_wave wall pl ht),r.certified.fields t ht,
    r.certified.fields 0 (by constructor <;> norm_num),m.ae (Lp.coeFn_sub Y T),
    m.ae (r.run.run 0).nominal.2.2.1] with z w f g a h
  rw [a,Pi.sub_apply,map_sub]
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    specialize f hz
    specialize g hz
    dsimp only at f g
    rw [MaxwellGroup.initial] at g
    rw [f.2,g.2,← smul_sub,add_sub_add_right_eq_sub]
    exact ⟨f.1,rfl⟩
  have e : Spatial.back z ∉ cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) := by
    intro i
    apply hz
    change Dilation.back (SI.light*Λ) z ∈ W
    rw [← CompleteRun.scale_back]
    exact sub i
  have eq : Y (Spatial.back z) = T (Spatial.back z) := w e
  rw [indicator_of_notMem hz,indicator_of_notMem hz,eq,sub_self,smul_zero]
  have k : T (Spatial.back z) = _ := h
  rw [k,RelBackground.read_electric,smul_zero]
  exact ⟨rfl,rfl⟩


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
