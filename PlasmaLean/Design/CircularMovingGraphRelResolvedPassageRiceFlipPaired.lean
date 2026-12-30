/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipStore

/-! # Uniform directional cap lower bounds on both actual tori -/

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


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

open IntervalTest
variable {B : Space → Space} {k : Collar B} {r₀ : Patch k U}
  {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N E H K : ℝ}

theorem SignAt.apply (f : SignAt b W (Set.range (Forms.torusMap R Z))
    (PhaseData.core R Z) w Λ H)
    (m : Measured r y K C) (obs : ObservationDomain v W w Λ A₀ D)
    {Q : Fin 4 → Measure Kinetic.Book} (laws : ∀ i, Kinetic.Dynamics D r.system i (Q i))
    (law : Law r (Gross.region (PhaseData.core R Z) (SI.light*Λ))
      ((SI.light*Λ) • Forms.torusMap R Z) Q)
    (e : EmbeddedTorus R Z) (cp : IsCompact (closure (PhaseData.core R Z)))
    (ne : (PhaseData.core R Z).Nonempty)
    (q : expand Λ (closure (PhaseData.core R Z)) ⊆ shieldInner v W w Λ)
    (h : E ≤ H) (i : Fin 4) (σ : ℝ) (s : |σ| = 1) (Δ : ℝ) (j : Δ ∈ Ioc (0:ℝ) 1)
    (u : 1 ≤ α i.castSucc.castSucc * Δ) :
    E * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc) ≤
      dirTotal (Q i) (Gross.region (PhaseData.core R Z) (SI.light*Λ)) σ Δ := by
  have l := mul_pos light_pos d.length
  have a := mark_edge e cp ne l
  have o : IsOpen (PhaseData.core R Z) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  let M : Space ≃ₜ Space := Homeomorph.smulOfNeZero (SI.light*Λ) l.ne'
  obtain ⟨c₀,_⟩ := law.phase
  have g := f m obs (laws i).toProcess a c₀.reg o cp q
    (law.data i (M.isOpenMap _ o).measurableSet) σ s Δ j u
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) g

/-- The amplitude threshold and coefficient agree for both directions, all four thermal
species and both marks. The delay cap ranges over the entire first second. -/
theorem paired_cost_unit (v : Device τ β) :
    ∃ δ₀ > (0:ℝ), ∀ W ⊆ thickening δ₀ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10,
    ∃ H > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop, BothDirCost b W w Λ H 1 := by
  obtain ⟨δ,p,k⟩ := Passage.surfaces_side v
  refine ⟨δ,p,?_⟩
  intro W s ε e c M x u J b
  obtain ⟨K,K',_,_,t,t',⟨r₀,i⟩,⟨r₁,i'⟩⟩ := k W s ε e
  obtain ⟨H,h,g⟩ := direction_ready r₀ t i b
  obtain ⟨H',h',g'⟩ := direction_ready r₁ t' i' b
  have a : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! u
    simp [u] at k
  refine ⟨min H H',lt_min h h',?_⟩
  intro w
  filter_upwards [g w,g' w] with Λ l l'
  constructor
  · intro L F K C A₀ D S y hi α d r Q m obs laws _
    exact l.apply m obs laws (device r m.preserved obs laws).1 v.pair.one.emb
      (a.subset v.pair.strict.subset).isCompact_closure n
      (fun _ k => m.preserved.clear.inner (subset_closure (v.pair.nest k))) (min_le_left ..)
  intro L F K C A₀ D S y hi α d r Q m obs laws _
  exact l'.apply m obs laws (device r m.preserved obs laws).2 v.pair.two.emb
    a.isCompact_closure (n.mono v.pair.strict.subset) m.preserved.clear.inner (min_le_right ..)

theorem paired_cost_signed (v : Device τ β) :
    ∃ δ₀ > (0:ℝ), ∀ W ⊆ thickening δ₀ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10,
    ∃ H > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∀ w : ℝ, ∀ᶠ Λ in atTop, BothDirCost b W w Λ H δ := by
  obtain ⟨δ,p,k⟩ := paired_cost_unit v
  refine ⟨δ,p,?_⟩
  intro W s ε e c M x u J b
  obtain ⟨H,h,g⟩ := k W s ε e b
  exact ⟨H,h,1,⟨zero_lt_one,le_rfl⟩,g⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
