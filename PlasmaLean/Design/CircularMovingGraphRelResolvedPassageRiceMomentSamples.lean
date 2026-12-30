/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentMesh

/-! # Counting power-transformed delays by layers -/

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

/-- Sum of powered delays over passages in the prescribed direction.
A missing successor contributes the full ten seconds raised to p. -/
def powered (A : Set Space) (σ p : ℝ) (z : Kinetic.Book) :=
  ∑ t ∈ times A σ z, (Capped.delay (allTimes A z) 10 t) ^ p

namespace Moment

def samples (A : Set Space) (σ p : ℝ) (n : ℕ) (z : Kinetic.Book) :=
  mesh (fun u => count (late A σ (u ^ p⁻¹)) z) ((10:ℝ)^p) n

theorem samples_limit (g : Good A i z) (u : 0 < p) (σ : ℝ) :
    Tendsto (fun n => samples A σ p n z) atTop (𝓝 (powered A σ p z)) := by
  let b := (10:ℝ)^p
  have a : 0 < b := by unfold b; positivity
  have m (n : ℕ) : samples A σ p n z = ∑ t ∈ times A σ z,
      Capped.mesh (Capped.delay (allTimes A z) 10 t ^ p) b n := by
    simp only [samples,mesh,Capped.mesh]
    rw [Finset.sum_comm (s:=times A σ z)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have r : j < n := Finset.mem_range.mp hj
    have f : 0 < (n:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) r
    have q : (j:ℝ)*(b/n) < b := by
      rw [← mul_div_assoc,div_lt_iff₀ f,mul_comm b]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast r) a
    have v : 0 ≤ (j:ℝ)*(b/n) := by positivity
    have e : ((j:ℝ)*(b/n)) ^ p⁻¹ < 10 :=
      (Real.rpow_inv_lt_iff_of_pos v (by norm_num) u).mpr q
    rw [count,← g.delay_filter e σ,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have l (t : ℝ) := Real.rpow_inv_lt_iff_of_pos v
      (Capped.delay_pos (F:=allTimes A z) (t:=t) (show (0:ℝ)<10 by norm_num)).le u
    simp only [l]
    rfl
  simp_rw [m,powered]
  exact tendsto_finsetSum _ fun _ _ => Capped.mesh_limit a
    (Real.rpow_nonneg (Capped.delay_pos (by norm_num : (0:ℝ)<10)).le _)
    (Real.rpow_le_rpow (Capped.delay_pos (by norm_num : (0:ℝ)<10)).le Capped.delay_le u.le)

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
