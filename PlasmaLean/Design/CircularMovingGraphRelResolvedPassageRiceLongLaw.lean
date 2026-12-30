/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongRatio

/-! # A single law for passage fractions and mean delays -/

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

/-- One fixed sign-pooled passage sample, on the same law used to count
first visits and to read the one-way Eulerian surface integral. -/
structure ReturnLaw (P : Measure Kinetic.Book) (A U : Set Space) (i : Fin 4)
    (ℓ a B C δ Z : ℝ) : Prop extends ClockData P A i where
  size : 0 < ℓ
  lower : 1 < B
  upper : 0 < C
  range : δ ∈ Ioc (0:ℝ) 1
  edge : Edge A U ℓ
  total : traffic P A = 2 * Z * ℓ^2
  final_count : lag P A 10 = P.real (reaching U ℓ)
  mean : 1 ≤ a*δ → Bill P A ℓ a B C δ
  tails : 1 ≤ a*δ → ∀ r ∈ Ioc (0:ℝ) δ, Band P A ℓ a B C r

variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space}

/-- Both the finite-return and the censored means decay like the inverse
square root of the scattering amplitude. -/
theorem ReturnLaw.means (h : ReturnLaw P A U i ℓ a B C δ Z₀) (p : 1 ≤ a*δ)
    {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) :
    0 < traffic P A - w * lag P A 10 ∧ meanDelay P A w ∈
      Icc (Real.sqrt δ / B^2/C/Real.sqrt a) (20*C*B^2/Real.sqrt a) :=
  (h.mean p).normalized h.size (zero_lt_one.trans h.lower) h.upper
    (pos_of_mul_pos_left (zero_lt_one.trans_le p) h.range.1.le) v

theorem ReturnLaw.fractions (h : ReturnLaw P A U i ℓ a B C δ Z₀) (p : 1 ≤ a*δ)
    {w r : ℝ} (v : w ∈ Icc (0:ℝ) 1) (q : r ∈ Ioc (0:ℝ) δ) :
    tailFraction P A w r ∈ Icc
      ((1/B^2)/C/Real.sqrt (max 1 (a*r))) (C*B^2/Real.sqrt (max 1 (a*r))) :=
  (h.tails p r q).normalized (h.mean p) h.toClockData h.size
    (zero_lt_one.trans h.lower) h.upper (q.2.trans (h.range.2.trans (by norm_num))) v

theorem ClockData.returns (h : ClockData P A i)
    (l : 0 < ℓ) (j : 0 < C) (k : SplitScale H C δ₀ B δ)
    (f : Roof P A ℓ a C) (r : Occupied P A ℓ a H δ₀)
    (e : Edge A U ℓ) (p : Kinetic.Process D Y i P) (c : IsClosed U)
    (t : traffic P A = 2*Z₀*ℓ^2) :
    ReturnLaw P A U i ℓ a B C δ Z₀ := by
  have v := visitors_meas p c l
  have y := h.terminal p e v
  have z : spanCost P A 10 ≤ 20*lag P A 10 := by
    rw [y]
    exact (h.integral p e v).2
  have b : 1 ≤ a*δ → ∀ u ∈ Ioc (0:ℝ) δ, Band P A ℓ a B C u :=
    fun w u g => k.band h f r l j g w
  exact ⟨h,l,k.step,j,k.small,e,t,y,
    fun u => h.bill (zero_lt_one.trans k.step) f k.small u (b u) z,b⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
