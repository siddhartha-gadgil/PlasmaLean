/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentRead

/-! # Discarding the terminal passage retains exactly the finite delays -/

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

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

def finitePowers (A : Set Space) (σ p : ℝ) (z : Kinetic.Book) :=
  ∑ t ∈ dirReturned A σ 0 z, Capped.delay (allTimes A z) 10 t ^ p

theorem Good.powered_finite (h : Good A i z) (σ p : ℝ) :
    finitePowers A σ p z = powered A σ p z - 10^p * count (Encounter.late A σ 10) z := by
  have f : dirReturned A σ 0 z = times A σ z \ late A σ 10 z := by
    ext t
    rw [dirReturned,← h.delay_filter (by norm_num : (10:ℝ) < 11)]
    have l := Capped.delay_pos (F:=allTimes A z) (t:=t) (show (0:ℝ) < 11 by norm_num)
    simp only [returned,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_filter,h.mem_all,
      h.mem_times,l]
    tauto
  have e : late A σ 10 z ⊆ times A σ z := Finset.sdiff_subset
  have g (t : ℝ) (m : t ∈ late A σ 10 z) :
      Capped.delay (allTimes A z) 10 t = 10 := by
    rw [← h.delay_filter (by norm_num : (10:ℝ)<11)] at m
    have a := (Capped.lt_delay_iff.mp (Finset.mem_filter.mp m).2).2
    rcases Capped.mem_options.mp (Capped.delay_mem (F:=allTimes A z)
        (d:=10) (t:=t)) with k|⟨v,q,b,l⟩
    · exact k
    have := a v q b
    have := Capped.delay_le (F:=allTimes A z) (d:=10) (t:=t)
    linarith
  rw [finitePowers,powered,f,eq_sub_iff_add_eq]
  refine Eq.trans ?_ (Finset.sum_sdiff e)
  congr 1
  rw [Finset.sum_congr rfl (g:=fun _ => (10:ℝ)^p)
    (fun t m => by rw [g t m]),Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem ClockData.finite_moment (h : ClockData P A i) (s : |σ| = 1) (u : 0 < p) :
    Integrable (finitePowers A σ p) P ∧
    dirMoment P A σ 1 p = (∫ z, finitePowers A σ p z ∂P) /
      ∫ z, count (dirReturned A σ 0) z ∂P := by
  have e := h.good.mono (fun _ g => g.powered_finite σ p)
  have a := (h.power_integral s u).1
  have b := (h.late s 10).const_mul ((10:ℝ)^p)
  refine ⟨(a.sub b).congr (EventuallyEq.symm e),?_⟩
  rw [dirMoment,integral_congr_ae (show finitePowers A σ p =ᵐ[P]
    fun z => powered A σ p z - 10^p * count (Encounter.late A σ 10) z from e),
    integral_sub a b,integral_const_mul,(h.dir_recorded s (by norm_num : (0:ℝ) ≤ 10)).2,
    h.dir_zero,one_mul]
  rfl

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
