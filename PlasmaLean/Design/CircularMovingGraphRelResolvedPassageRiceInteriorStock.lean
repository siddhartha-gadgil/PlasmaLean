/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowPaired

/-! # Transverse populations throughout the interval from one to ten seconds -/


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

theorem after_one (x : Zone a₀ c 1) (i : Fin 4) (ht : t ∈ Icc (1:ℝ) 10) :
    0.003 < (speciesLaw x i.castSucc.castSucc t).real univ := by
  have z : t ∈ I := ⟨zero_le_one.trans ht.1,ht.2⟩
  rw [Operation.population x z i]
  obtain ⟨d,tr,s,e⟩ := x.particle_counts z
  have lo := x.burn_floor z
  have hi := x.burn_cap z
  have j := x.transfer_scaled z
  change 3 * x.s.fast t ≤ 0.00652*1 at j
  have a := (x.emissions z).1
  change (x.helium t).real univ + (x.s.burn t - x.s.fast t) = x.s.burn t at a
  fin_cases i
  · change 0.003 < (x.deuterons t).real univ
    linarith only [d,hi,ht.2]
  · change 0.003 < (x.tritons t).real univ
    linarith only [tr,hi,ht.2]
  · change 0.003 < (x.electrons z).real univ
    linarith only [e]
  change 0.003 < (x.slow t).real univ
  linarith only [a,s,j,lo,ht.1]

theorem occupied_momentum (x : Zone a₀ c 1) (i : Fin 4) (ht : t ∈ Icc (1:ℝ) 10) :
    ∃ p : Space, 0 < Gross.density x i (t,p) := by
  have z : t ∈ I := ⟨zero_le_one.trans ht.1,ht.2⟩
  let j := i.castSucc.castSucc
  have e := (inventory x j).eval t z (fun _ => 1) measurable_const
  rw [integral_const,smul_eq_mul,mul_one] at e
  by_contra! h
  have q (p : Space) : (inventory x j).f t p * 1 = 0 := by
    have t := h p
    unfold Gross.density at t
    rw [mul_one]
    exact (mul_eq_zero.mp (le_antisymm t (Gross.density_nonneg x _ z p))).resolve_left
      (by positivity)
  rw [show (fun p => (inventory x j).f t p * 1) = fun _ => 0 from funext q,integral_zero] at e
  exact (show (0:ℝ) < (speciesLaw x j t).real univ from
    lt_trans (by norm_num) (after_one x i ht)).ne e

theorem time_normal (x : Zone a₀ c 1) (i : Fin 4) {N : Space} (hn : N ≠ 0)
    (ht : t ∈ Icc (1:ℝ) 10) :
    ∃ p : Space, 0 < Gross.density x i (t,p) ∧
      ⟪SI.speed i p,N⟫ ≠ 0 := by
  obtain ⟨p,hp⟩ := occupied_momentum x i ht
  suffices ∃ u : Space, 0 < Gross.density x i (t,u) ∧ ⟪u,N⟫ ≠ 0 by
    obtain ⟨u,hu,h⟩ := this
    refine ⟨u,hu,?_⟩
    rw [SI.speed,Cuts.Capped.speedField,real_inner_smul_left,real_inner_smul_left]
    exact mul_ne_zero light_pos.ne' (mul_ne_zero (inv_ne_zero
      (Cuts.Capped.shell_pos (SI.rest_pos _) _).ne') h)
  by_cases e : ⟪p,N⟫ = 0
  · have c : Continuous (fun s : ℝ => Gross.density x i (t,p + s • N)) :=
      (Gross.density_cont x _).comp (by fun_prop)
    have u := c.continuousWithinAt (x:=0) (s:=Ioi 0)
    have q : 0 < Gross.density x i (t,p+(0:ℝ) • N) := by simpa using hp
    have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,m⟩ := (a.and (u.eventually (lt_mem_nhds q))).exists
    refine ⟨_,m,?_⟩
    rw [inner_add_left,e,zero_add,real_inner_smul_left]
    exact mul_ne_zero (ne_of_gt ht) (real_inner_self_pos.mpr hn).ne'
  exact ⟨p,hp,e⟩

end Interior
end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
