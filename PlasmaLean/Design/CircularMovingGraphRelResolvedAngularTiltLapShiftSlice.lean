/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltImpulseFamily

/-! # The two time sections of a retarded triangle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

namespace Triangle

variable (G : ℝ → Ray → ℝ → ℝ)

def clip (t u : ℝ) (z : Ray × ℝ) :=
  if u+z.2 ≤ t then G u z.1 z.2 else 0

theorem slice (h : ℝ → ℝ) {v : ℝ} (hv : v ∈ Icc 0 t) :
    (∫ u in Icc (0:ℝ) t, if v+u ≤ t then h u else 0) =
      ∫ u in (0:ℝ)..(t-v), h u := by
  have e : (fun u => if v+u ≤ t then h u else 0) = (Iic (t-v)).indicator h := by
    ext u
    by_cases a : v+u ≤ t
    · have hh : u ∈ Iic (t-v) := by rw [mem_Iic]; linarith
      rw [indicator_of_mem hh]; simp [a]
    · have hh : u ∉ Iic (t-v) := by rw [mem_Iic]; linarith
      rw [indicator_of_notMem hh]; simp [a]
  have e' : Iic (t-v) ∩ Icc 0 t = Icc 0 (t-v) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans (sub_le_self _ hv.1)⟩⟩
  change (∫ u in Icc (0:ℝ) t, (fun z => if v+z ≤ t then h z else 0) u) = _
  rw [e,integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    e',intervalIntegral.integral_of_le (sub_nonneg.mpr hv.2),integral_Icc_eq_integral_Ioc]

theorem clip_left {u : ℝ} (hu : u ∈ Icc 0 t) (w : Ray) :
    (∫ s in Icc (0:ℝ) t, clip G t u (w,s)) =
      ∫ s in (0:ℝ)..(t-u), G u w s :=
  slice (G u w) hu

theorem clip_right {s : ℝ} (hs : s ∈ Icc 0 t) (w : Ray) :
    (∫ u in Icc (0:ℝ) t, clip G t u (w,s)) =
      ∫ u in (0:ℝ)..(t-s), G u w s := by
  simp_rw [clip,add_comm _ s]
  exact slice (fun u => G u w s) hs

end Triangle

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
