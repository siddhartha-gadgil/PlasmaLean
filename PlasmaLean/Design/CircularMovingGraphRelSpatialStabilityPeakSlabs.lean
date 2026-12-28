/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPlanes

/-! # Uniform rates at all positive widths for possibly inactive species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}



/-- The same estimate covers arbitrary measurable groups of offsets. -/
theorem observation_set (late : Late r.run M) (sg : Sample.Singular L angle)
    (he : 0 < ε) (ht : t ∈ Icc (0:ℝ) 10)
    (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (p : 1 ≤ Λ)
    {J : Set ℝ} (meas : MeasurableSet J) (inc : J ⊆ Ioo (-SI.light) SI.light) :
    (∫ x in {x : Space | x 1 ∈ J}, observation r t x) ≤
      volume.real J * (cap ε par N M * areaCost κ ρ * Λ) := by
  let g := J.indicator (fun _ => (1:ℝ))
  have m : Measurable g := measurable_const.indicator meas
  have b (z) : ‖g z‖ ≤ 1 := by by_cases h : z ∈ J <;> simp [g,h]
  have i := obs_int (r:=r) he t
  have k := plane_weight i m b
  have eq : (fun x : Space => g (x 1) * observation r t x) =
      {x : Space | x 1 ∈ J}.indicator (observation r t) := by
    funext x
    by_cases h : x 1 ∈ J <;> simp [g,h]
  have eq' : (fun y => g y * plane (observation r t) y) =
      J.indicator (plane (observation r t)) := by
    funext y
    by_cases h : y ∈ J <;> simp [g,h]
  have v : MeasurableSet {x : Space | x 1 ∈ J} :=
    (show Measurable (fun x : Space => x 1) by fun_prop) meas
  rw [eq,eq',integral_indicator v,integral_indicator meas] at k
  rw [k,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (plane_int i).restrict (integrableOn_const
    (measure_ne_top_of_subset inc measure_Ioo_lt_top.ne)) ?_
  exact ae_mono (Measure.restrict_mono inc le_rfl) (observation_plane late sg he ht sh pr p)

theorem physical_slab (late : Late r.run M) (sg : Sample.Singular L angle)
    (he : 0 < ε) (ht : t ∈ Icc (0:ℝ) 10)
    (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (p : 1 ≤ Λ)
    {z : ℝ} (hz : |z| ≤ 1) (hu : u ∈ Ioc (0:ℝ) 1) :
    slabRate r z u t ≤ cap ε par N M * areaCost κ ρ * Λ := by
  have inc : Icc (z-u) (z+u) ⊆ Ioo (-SI.light) SI.light := by
    intro y hy
    obtain ⟨a,b⟩ := abs_le.mp hz
    constructor <;> linarith only [hu.2,a,b,hy.1,hy.2,show 2 < SI.light by norm_num [SI.light] ]
  have eq : Bands.strip z u = {x : Space | x 1 ∈ Icc (z-u) (z+u)} := by
    ext x
    change |x 1-z| ≤ u ↔ _
    rw [abs_le,mem_ofPred,mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have a := observation_set late sg he ht sh pr p measurableSet_Icc inc
  rw [Real.volume_real_Icc,max_eq_left (by linarith [hu.1]),
    show z+u-(z-u) = 2*u by ring] at a
  rw [slabRate,eq,inv_mul_le_iff₀ (mul_pos (by norm_num) hu.1)]
  exact a

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
