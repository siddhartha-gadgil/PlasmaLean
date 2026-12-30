/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllBand
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowTime

/-! # A uniform positive thermal population in short bins near one second -/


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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}

variable {a₀ : Preparation}

theorem uniform_mass (x : Zone a₀ c 1) (i : Fin 4) {p : Space} (h : 0 < Gross.density x i (1,p))
    {ρ : ℝ} (r : 0 < ρ) :
    ∃ V > (0:ℝ), ∃ d ∈ Ioc (0:ℝ) 1,
      ∀ s ∈ Icc (1:ℝ) (1+d), ∀ Δ ∈ Ioc (0:ℝ) d,
        ENNReal.ofReal (V*Δ) ≤ ∫⁻ t in Icc (s-Δ) (s+Δ), Gross.phase x i t (ball p ρ) := by
  let u := Gross.density x i (1,p)/2
  have pu : 0 < u := half_pos h
  have m : ∀ᶠ z in 𝓝 ((1:ℝ),p), u < Gross.density x i z :=
    (Gross.density_cont x i).continuousAt.eventually (lt_mem_nhds (half_lt_self h))
  obtain ⟨δ,pδ,g⟩ := Metric.eventually_nhds_iff.mp m
  let T := min (δ/4) 1
  let R := min δ ρ
  have e : 0 < T := lt_min (by positivity) (by norm_num)
  have j : 0 < R := lt_min pδ r
  have pos : 0 < ENNReal.ofReal u * volume (ball p R) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr pu).ne' (measure_ball_pos volume p j).ne'
  obtain ⟨V,_,q,b⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  refine ⟨V,ENNReal.ofReal_pos.mp q,T,⟨e,min_le_right _ _⟩,?_⟩
  intro s hs Δ hΔ
  have subset : Icc s (s+Δ) ⊆ Icc (s-Δ) (s+Δ) :=
    Icc_subset_Icc (sub_le_self _ hΔ.1.le) le_rfl
  have lower : ENNReal.ofReal (V*Δ) ≤ ∫⁻ _ in Icc s (s+Δ),
      ∫⁻ _ in ball p R, ENNReal.ofReal u := by
    rw [setLIntegral_const,setLIntegral_const,Real.volume_Icc,add_sub_cancel_left,
      ENNReal.ofReal_mul (ENNReal.ofReal_pos.mp q).le]
    exact mul_le_mul_left b.le _
  refine lower.trans ((setLIntegral_mono' measurableSet_Icc ?_).trans
    (lintegral_mono_set subset))
  intro t ht
  rw [Gross.phase,withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_mono' measurableSet_ball ?_).trans
    (lintegral_mono_set (ball_subset_ball (min_le_right δ ρ)))
  intro z hz
  apply ENNReal.ofReal_le_ofReal
  refine (g (y:=(t,z)) ?_).le
  rw [Prod.dist_eq]
  refine max_lt ?_ ((mem_ball.mp hz).trans_le (min_le_left _ _))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hs.1.trans ht.1))]
  linarith [ht.2,hs.2,hΔ.2,show T ≤ δ/4 from min_le_left _ _]

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
