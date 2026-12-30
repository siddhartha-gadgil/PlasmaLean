/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerRamp

/-! # Short-time transport of the two dipole moments -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

theorem near_right {f : ℝ → MaxwellGroup.State} (h : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p : 0 < δ) :
    ∃ c > (0:ℝ), ∀ t ∈ Icc (0:ℝ) c, ‖f t - f 0‖ ≤ δ := by
  obtain ⟨c,q,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h (ball_mem_nhds _ p))
  refine ⟨c,q,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with u|u
  · simpa [← u] using p.le
  rw [← dist_eq_norm]
  exact (mem_ball.mp (h ⟨u,ht.2⟩)).le

include l

theorem transient_near (i : Fin 6) (p : 0 < δ) :
    ∃ c > (0:ℝ), ∀ s ∈ Icc (0:ℝ) c, ∀ r ∈ Icc (0:ℝ) c,
      ‖free r (transient l i s) - scatter l i‖ ≤ δ := by
  have a := transient_limit l i
  rw [← transient_zero] at a
  obtain ⟨c,q,f⟩ := near_right a (half_pos p)
  obtain ⟨d,m,g⟩ := near_right
    ((free_cont (scatter l i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (half_pos p)
  refine ⟨min c d,lt_min q m,?_⟩
  intro s hs r hr
  have e := f s (Icc_subset_Icc_right (min_le_left ..) hs)
  have j := g r (Icc_subset_Icc_right (min_le_right ..) hr)
  rw [transient_zero] at e
  rw [free_zero] at j
  refine (norm_sub_le_norm_sub_add_norm_sub _ (free r (scatter l i)) _).trans ?_
  rw [← map_sub,(free r).norm_map]
  exact (add_le_add e j).trans_eq (add_halves _)

theorem pulseSlope_near (p : 0 < δ) :
    ∃ c > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ t > (0:ℝ), (1+α 0+α 2)*t ≤ c → ∀ s ∈ Ioc (0:ℝ) t,
    ‖free (t-s) (pulseSlope l α s) - pulseSlope l α 0‖ ≤ δ * (α 0 + α 2) := by
  obtain ⟨c,q,f⟩ := transient_near l 0 p
  obtain ⟨d,g,h⟩ := transient_near l 2 p
  refine ⟨min c d,lt_min q g,?_⟩
  intro α hp t pt ht s hs
  have p₀ := hp 0
  have p₂ := hp 2
  have h₀ : t-s ∈ Icc (0:ℝ) (min c d) :=
    ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1.le).trans
      ((le_mul_of_one_le_left pt.le (by linarith)).trans ht)⟩
  have j (i : Fin 6) (u : α i ≤ 1 + α 0 + α 2) :
      α i*s ∈ Icc (0:ℝ) (min c d) :=
    ⟨mul_nonneg (hp i) hs.1.le,(mul_le_mul u hs.2 hs.1.le (by positivity)).trans ht⟩
  have e := f _ (Icc_subset_Icc_right (min_le_left ..) (j 0 (by linarith)))
    _ (Icc_subset_Icc_right (min_le_left ..) h₀)
  have k := h _ (Icc_subset_Icc_right (min_le_right ..) (j 2 (by linarith)))
    _ (Icc_subset_Icc_right (min_le_right ..) h₀)
  rw [pulseSlope_zero,pulseSlope,map_add,free_smul,free_smul,add_sub_add_comm,
    ← smul_sub,← smul_sub]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg p₀,Real.norm_of_nonneg p₂,mul_comm δ,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left e p₀) (mul_le_mul_of_nonneg_left k p₂)

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
