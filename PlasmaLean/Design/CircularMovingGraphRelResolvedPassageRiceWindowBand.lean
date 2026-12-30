/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowMass

/-! # Transverse velocity bands with positive mass proportional to bin width -/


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

variable {a : Preparation}

structure Band (x : Zone a c 1) (i : Fin 4) (n : Space) where
  centre : Space
  radius : ℝ
  ε : ℝ
  count : ℝ
  speed : ℝ
  tolerance : 0 < ε
  positive : 0 < count
  moving : 0 < speed
  window : ℝ
  limit : window ∈ Ioc (0:ℝ) 1
  mass : ∀ s ∈ Icc (1:ℝ) (1+window), ∀ Δ ∈ Ioc (0:ℝ) window,
    ENNReal.ofReal (count*Δ) ≤ ∫⁻ t in Icc (s-Δ) (s+Δ), Gross.phase x i t (ball centre radius)
  transverse : ∀ p ∈ ball centre radius, ∀ m : Space, dist m n < ε →
    ∀ t : ℝ, 1 ≤ t → speed ≤ t * Rapid.weight i t p * ⟪p,m⟫ * ⟪SI.speed i p,m⟫

theorem band_exists (x : Zone a c 1) (i : Fin 4) (hn : n ≠ 0) :
    Nonempty (Band x i n) := by
  obtain ⟨p,hp,h⟩ := one_normal x i hn
  obtain ⟨δ,b,R,pδ,pb,pR,g⟩ := tube i p n h
  obtain ⟨V,pV,T,hT,m⟩ := uniform_mass x i hp pδ
  refine ⟨⟨p,δ,δ,V,(b^2)^2/(2*(R+1))*b^2,pδ,pV,
    by positivity,T,hT,m,?_⟩⟩
  intro z hz u hu t ht
  obtain ⟨r,j,l⟩ := g z hz u hu
  have q := zero_lt_one.trans_le ht
  rw [velocity_eq _ _ _ q]
  have e := Rapid.energy_pos (inv_pos.mpr q) z
  have d := (Rapid.energy_le (inv_pos.mpr q) z).trans (add_le_add l (inv_le_one_of_one_le₀ ht))
  refine mul_le_mul (div_le_div₀ (sq_nonneg _) ?_ (by positivity) ?_) ?_
    (sq_nonneg _) (by positivity)
  · exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ pb.le j 2) 2
  · exact mul_le_mul_of_nonneg_left d (by norm_num)
  · simpa only [sq_abs] using pow_le_pow_left₀ pb.le r 2

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
