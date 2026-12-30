/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortExpected
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortAlternate

/-! # A first-return pair forces a grid drop -/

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

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

def separates (g : Phase → ℝ) (z : Kinetic.Book) (r s : ℝ) : Prop :=
  (∀ᶠ q in 𝓝[I] r, g (travel z q) = 1) ∧
    (∀ᶠ q in 𝓝[I] s, g (travel z q) = 0)

def seen (A : Set Space) (σ Δ : ℝ) (g : Phase → ℝ) (z : Kinetic.Book) :=
  (quick A σ Δ z).filter fun r =>
    ∃ s ∈ times A (-σ) z, r < s ∧ s ≤ r + Δ ∧
      (∀ t ∈ hits A z, r < t → s ≤ t) ∧ separates g z r s

theorem monotone {k : ℕ} (l : j ≤ k) (m : k ≤ 10*(n+1)) :
    Kinetic.instant (tick n j) ≤ Kinetic.instant (tick n k) := by
  rw [tick_time (l.trans m),tick_time m]
  exact div_le_div_of_nonneg_right (by exact_mod_cast l) (by positivity)

theorem record (h : Good A i z) (p : CausalPath z) (d : 0 < Δ) {r s : ℝ}
    (a : r ∈ hits A z) (b : s ∈ hits A z) (o : r < s) (q : s ≤ r + Δ)
    (v : separates g z r s) :
    ∀ᶠ n in atTop, ∃ l ∈ drops (reading g z n) (near (band A Δ) z n) (10*(n+1)),
      Kinetic.instant (tick n l) ∈ Ioo r s := by
  have k := (tendsto_nhdsWithin_iff.mp (h.after_limit a)).1
  have j := (tendsto_nhdsWithin_iff.mp (prior_limit b.1)).1
  filter_upwards [k.eventually_lt j o,(h.after_limit a).eventually v.1,
    (prior_limit b.1).eventually v.2] with n lt g₁ g₀
  have u := h.bin_lt b n
  have w := h.bin_lt a n
  have m : bin n r + 1 ≤ bin n s := by
    by_contra! y
    exact lt.not_ge (monotone y.le w)
  have c (l) (i : l ∈ Icc (bin n r + 1) (bin n s)) :
      Kinetic.instant (tick n l) ∈ Ioo r s :=
    ⟨lt_of_lt_of_le (h.between a n).2 (monotone i.1 (i.2.trans u.le)),
      lt_of_le_of_lt (monotone i.2 u.le) (h.between b n).1⟩
  have y (l) (i : l ∈ Icc (bin n r + 1) (bin n s)) : near (band A Δ) z n l := by
    have x := c l i
    have e := p _ a.1 _ (tick n l).property x.1.le
    refine mem_thickening_iff.mpr ⟨_,a.2,e.trans_lt ?_⟩
    rw [← mul_assoc,show 2*SI.light*Δ = SI.light*(2*Δ) by ring]
    exact mul_lt_mul_of_pos_left (by change Kinetic.instant (tick n l) - r < 2*Δ; linarith [x.2])
      light_pos
  obtain ⟨l,k,b,e⟩ := detect m u.le y (v:=reading g z n) g₁ g₀
  exact ⟨_,k,c _ ⟨b,e.le⟩⟩

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
