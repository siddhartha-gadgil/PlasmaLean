/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidSurvey

/-! # Absolute contact ceiling below the reference scattering strength -/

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

variable {B : Space → Space} {k : Collar B} {U : Set Space}
    {t K C M₀ L₀ : ℝ} {R : Measure Book} {r : Measurement d}

def slowCost (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B) (i : Fin 4) :=
  let P := radius b i
  let L₀ := span k i P
  (entryDensity b i).toReal + |diffusion x k i L₀| + |drift x k i P SI.light L₀|

theorem slow_cost (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (i : Fin 4) (p : 1 ≤ ℓ) (q : t ∈ Icc (0:ℝ) 1) :
    burden b k ℓ i (radius b i) SI.light (span k i (radius b i)/ℓ) t ≤ slowCost b k i := by
  rw [cost_scale _ _ _ _ _ _ _ (one_pos.trans_le p)]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_nonneg q.1]
    exact mul_le_of_le_one_left (abs_nonneg _) q.2
  refine (le_abs_self _).trans ?_
  rw [abs_div,abs_of_pos (one_pos.trans_le p)]
  exact div_le_self (abs_nonneg _) p

theorem slow_upper (s : Magnetic.Ready k v ε W U M₀ w Λ b) (h : Measured r y K C)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (l : 1 ≤ SI.light*Λ) (a : α i.castSucc.castSucc ∈ Icc (0:ℝ) 1) :
    R.real (reaching U (SI.light*Λ)) ≤
      (3*M₀*span k i (radius b i) * slowCost b k i) * (SI.light*Λ)^2 := by
  obtain ⟨n,q⟩ := s.small i
  have u := radius_spec h i
  have p := one_pos.trans_le l
  have z := burden_nonneg b k i p u.positive.le light_pos.le n.1 a.1
  refine (measured_contacts h s.surface.geom s.surface.smooth s.safe obs g u
    light_pos.le (Speed.light _ _) n a.1).trans ?_
  have m := s.surface.thin _ ⟨mul_nonneg (by norm_num) n.1.le,q⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (pow_pos p 3).le) z).trans ?_
  have b₀ := s.surface.price
  have j := n.1
  refine (mul_le_mul_of_nonneg_left (slow_cost b k i l a)
    (mul_nonneg (pow_pos p 3).le (mul_nonneg b₀.le (mul_nonneg (by norm_num) j.le)))).trans_eq ?_
  field_simp

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
