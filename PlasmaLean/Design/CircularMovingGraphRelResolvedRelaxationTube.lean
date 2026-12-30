/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationAverage
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerNear

/-! # Uniform strong continuity of the free group on a full relaxation curve -/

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

namespace Relaxation

theorem movement_tube {E : Type} [NormedAddCommGroup E] (F : ℝ → E → E)
    (c : Continuous (fun z : ℝ × E => F z.1 z.2)) (g : ∀ x, F 0 x = x)
    {K : Set E} (k : IsCompact K) (p : 0 < δ) :
    ∃ a > (0:ℝ), ∀ s ∈ Icc (0:ℝ) a, ∀ A ∈ K, ‖F s A - A‖ ≤ δ := by
  let H := {z : ℝ × E | ‖F z.1 z.2 - z.2‖ < δ}
  have j : {(0:ℝ)} ×ˢ K ⊆ H := by
    rintro ⟨s,B⟩ ⟨i,_⟩
    change s = 0 at i
    change ‖F s B - B‖ < δ
    simpa [i,g] using p
  have y : IsOpen H := isOpen_lt (c.sub continuous_snd).norm continuous_const
  obtain ⟨U,V,o,_,u,v,m⟩ := generalized_tube_lemma isCompact_singleton k y j
  obtain ⟨a,h,c⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (o.mem_nhds (u (mem_singleton _))))
  refine ⟨a,h,?_⟩
  intro s hs B b
  have e : s ∈ U := hs.1.eq_or_lt.elim (fun z => z ▸ u (mem_singleton _))
    (fun z => c ⟨z,hs.2⟩)
  exact (show ‖F s B-B‖ < δ from m (show (s,B) ∈ U ×ˢ V from ⟨e,v b⟩)).le

theorem free_curve {f : ℝ → MaxwellGroup.State} (c : ContinuousOn f (Ici 0))
    (h : Tendsto f atTop (𝓝 V)) (p : 0 < δ) :
    ∃ a > (0:ℝ), ∀ s ∈ Icc (0:ℝ) a, ∀ t ≥ (0:ℝ), ‖free s (f t) - f t‖ ≤ δ := by
  obtain ⟨r,q⟩ := eventually_atTop.1 (h (ball_mem_nhds _ (show 0 < δ/3 by positivity)))
  have k : IsCompact (insert V (f '' Icc 0 r)) :=
    (isCompact_Icc.image_of_continuousOn (c.mono Icc_subset_Ici_self)).insert _
  obtain ⟨a,j,m⟩ := movement_tube (fun r A => free r A) free_joint free_zero k (show 0 < δ/3 by positivity)
  refine ⟨a,j,?_⟩
  intro s hs t ht
  rcases le_total t r with u|u
  · exact (m s hs _ (mem_insert_of_mem _ (mem_image_of_mem _ ⟨ht,u⟩))).trans (by linarith)
  have b : ‖f t - V‖ ≤ δ/3 := by rw [← dist_eq_norm]; exact (mem_ball.mp (q t u)).le
  have e := m s hs V (mem_insert _ _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (free s V) _).trans ?_
  rw [← map_sub,(free s).norm_map]
  have g := norm_sub_le_norm_sub_add_norm_sub (free s V) V (f t)
  rw [norm_sub_rev V] at g
  linarith only [g,b,e]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
