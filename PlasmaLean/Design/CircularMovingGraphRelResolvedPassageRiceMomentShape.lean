/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentCompare

/-! # Comparison with an explicit unit-interval distribution -/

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

namespace Moment

def shape (a p x : ℝ) := 1 / Real.sqrt (max 1 (a * x ^ p⁻¹))

def unit (a p : ℝ) := ∫ x in (0:ℝ)..1, shape a p x

theorem shape_anti (l : 0 ≤ a) (q : 0 < p) :
    AntitoneOn (shape a p) (Icc 0 1) := by
  intro x r y _ o
  exact one_div_le_one_div_of_le
    (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_left ..)))
    (Real.sqrt_le_sqrt (max_le_max le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow r.1 o (by positivity)) l)))

end Moment

open Moment

theorem Directed.compare (h : Directed P A U i ℓ a B C δ Z₀) (s : |σ| = 1)
    (k : 1 ≤ a*δ) {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) (u : 0 < p) :
    dirMoment P A σ w p ∈ Icc
      ((δ^p*((1/B^2)/C))*unit a p) (((10:ℝ)^p/δ^p*(C*B^2))*unit a p) := by
  have z := h.range.1
  have q := h.upper
  have b := zero_lt_one.trans h.lower
  have l := pos_of_mul_pos_left (zero_lt_one.trans_le k) z.le
  have j : δ^p ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, Real.rpow_le_one z.le h.range.2 u.le⟩
  rw [h.moment_eq s u w]
  refine Moment.compare (f:=fun x => dirFraction P A σ w (x ^ p⁻¹))
    j (Real.one_le_rpow (by norm_num) u.le) ?_ ?_ (shape_anti l.le u)
      (by unfold Moment.shape; positivity) (by positivity) (by positivity) ?_
  · exact fun _ r _ _ o => h.frac_anti s k v (Real.rpow_le_rpow r.1 o (by positivity))
  · rw [Real.rpow_rpow_inv (by norm_num) u.ne']
    exact h.frac_pos s k v le_rfl
  intro x r
  have a₀ : x ^ p⁻¹ ∈ Ioc (0:ℝ) δ :=
    ⟨Real.rpow_pos_of_pos r.1 _,(Real.rpow_le_rpow r.1.le r.2
      (by positivity : 0 ≤ p⁻¹)).trans_eq (Real.rpow_rpow_inv z.le u.ne')⟩
  simpa only [Moment.shape,mul_one_div] using h.fractions s k v a₀

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
