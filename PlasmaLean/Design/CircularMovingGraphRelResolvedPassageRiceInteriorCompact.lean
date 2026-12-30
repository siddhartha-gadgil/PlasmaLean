/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceInteriorUniform

/-! # Compactness makes the transverse detection uniform from one second on -/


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
namespace Interior
variable {a₀ : Preparation}

theorem bands (x : Zone a₀ c 1) (i : Fin 4) (hn : n ≠ 0) :
    Nonempty (Band x i n (Icc 1 10)) := by
  refine isCompact_Icc.induction_on (p:=fun T => Nonempty (Band x i n T))
    ⟨Band.empty _ _ _⟩ (fun _ _ sub h => h.map (fun a => a.shrink sub))
    (fun _ _ a b => a.elim fun u => b.map (fun v => u.merge v)) ?_
  intro s hs
  obtain ⟨p,hp,h⟩ := time_normal x i hn hs
  obtain ⟨δ,b,R,pδ,pb,pR,g⟩ := tube i p n h
  let u := Gross.density x i (s,p)/2
  have pu : 0 < u := half_pos hp
  have m : ∀ᶠ z in 𝓝 (s,p), u < Gross.density x i z :=
    (Gross.density_cont x i).continuousAt.eventually (lt_mem_nhds (half_lt_self hp))
  obtain ⟨l,pl,j⟩ := Metric.eventually_nhds_iff.mp m
  have pos : 0 < ENNReal.ofReal u * volume (ball p (min l δ)) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr pu).ne'
      (measure_ball_pos volume p (lt_min pl pδ)).ne'
  obtain ⟨V,_,q,a⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  refine ⟨ball s l,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ pl),
    ⟨⟨ball p (min l δ),δ,V,(b^2)^2/(2*(R+1))*b^2,isOpen_ball,pδ,
      ENNReal.ofReal_pos.mp q,by positivity,?_,?_⟩⟩⟩
  · intro t ht
    rw [Gross.phase,withDensity_apply _ measurableSet_ball]
    refine a.le.trans ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball ?_
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    refine (j (y:=(t,z)) ?_).le
    rw [Prod.dist_eq]
    exact max_lt ht ((mem_ball.mp hz).trans_le (min_le_left _ _))
  intro z hz u hu t ht
  obtain ⟨r,j,l⟩ := g z (ball_subset_ball (min_le_right _ _) hz) u hu
  have q := zero_lt_one.trans_le ht
  rw [velocity_eq _ _ _ q]
  have e := Rapid.energy_pos (inv_pos.mpr q) z
  have d := (Rapid.energy_le (inv_pos.mpr q) z).trans (add_le_add l (inv_le_one_of_one_le₀ ht))
  refine mul_le_mul (div_le_div₀ (sq_nonneg _) ?_ (by positivity) ?_) ?_
    (sq_nonneg _) (by positivity)
  · exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ pb.le j 2) 2
  · exact mul_le_mul_of_nonneg_left d (by norm_num)
  · simpa only [sq_abs] using pow_le_pow_left₀ pb.le r 2

end Interior
end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
