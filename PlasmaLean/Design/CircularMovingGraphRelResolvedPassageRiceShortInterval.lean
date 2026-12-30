/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortAdapted

/-! # Localized drift near the crossing surface -/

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

def CausalPath (z : Kinetic.Book) : Prop :=
  ∀ r ∈ I, ∀ s ∈ I, r ≤ s →
    dist (particlePosition z s) (particlePosition z r) ≤ SI.light*(s-r)

theorem causal (p : Process D Y i P) : ∀ᵐ z ∂P, CausalPath z := by
  filter_upwards [p.histories] with z h
  intro r a s b l
  obtain ⟨_,_,_,_,_,_,k,_⟩ := h
  rw [dist_eq_norm]
  rcases k _ a _ b l with ⟨_,u|u⟩
  · rw [particlePosition,particlePosition,u,sub_self,norm_zero]
    exact mul_nonneg light_pos.le (sub_nonneg.mpr l)
  exact (k _ a _ b l).1.2.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub u.2.2 u.1.1) light_pos.le)

def band (A : Set Space) (Δ : ℝ) := thickening (2*(SI.light*Δ)) (frontier A)
def wide (A : Set Space) (Δ : ℝ) := thickening (3*(SI.light*Δ)) (frontier A)

theorem localize (h : CausalPath z) (v : j < 10*(n+1))
    (q : 1 / ((n:ℝ)+1) ≤ Δ) (b : near (band A Δ) z n j)
    (m : t ∈ Ioc (Kinetic.instant (tick n j)) (Kinetic.instant (tick n (j+1)))) :
    particlePosition z t ∈ wide A Δ := by
  obtain ⟨x,e,k⟩ := mem_thickening_iff.mp b
  have a := h _ (tick n j).property _ (Tally.sub_interval v ⟨m.1.le,m.2⟩) m.1.le
  have y := (sub_le_sub_right m.2 (Kinetic.instant (tick n j))).trans_eq (tick_step v).2
  refine mem_thickening_iff.mpr ⟨x,e,(dist_triangle _ (particlePosition z (Kinetic.instant (tick n j))) _).trans_lt ?_⟩
  have i := a.trans (mul_le_mul_of_nonneg_left (y.trans q) light_pos.le)
  change dist (particlePosition z t) (particlePosition z (Kinetic.instant (tick n j))) ≤ SI.light*Δ at i
  linarith

def cost (E : Set Space) (g : Phase → ℝ) (s : Phase) : ℝ :=
  if s.2.1 ∈ E then |g s| else 0

theorem cost_le (E : Set Space) (g : Phase → ℝ) (s : Phase) : cost E g s ≤ |g s| := by
  unfold cost
  split
  · exact le_rfl
  exact abs_nonneg _

theorem cost_pos (E : Set Space) (g : Phase → ℝ) (s : Phase) : 0 ≤ cost E g s := by
  unfold cost
  split
  · exact abs_nonneg _
  exact le_rfl

theorem cost_meas (e : MeasurableSet E) (m : Measurable g) : Measurable (cost E g) :=
  Measurable.ite (e.preimage measurable_snd.fst) (continuous_abs.measurable.comp m) measurable_const

theorem cost_int (e : MeasurableSet E) {μ : Measure Phase}
    (k : Integrable g μ) : Integrable (cost E g) μ :=
  k.norm.indicator (e.preimage measurable_snd.fst) |>.congr (ae_of_all _ fun s => by
    simp only [indicator,cost,mem_preimage,Real.norm_eq_abs])

theorem localized (h : CausalPath z) (v : j < 10*(n+1))
    (q : 1 / ((n:ℝ)+1) ≤ Δ) (b : near (band A Δ) z n j)
    (m : IntegrableOn (fun t => g (travel z t)) (lived z))
    (k : IntegrableOn (fun t => cost (wide A Δ) g (travel z t)) (lived z)) :
    -Kinetic.along g (Kinetic.instant (tick n j)) (Kinetic.instant (tick n (j+1))) z ≤
    Kinetic.along (cost (wide A Δ) g) (Kinetic.instant (tick n j)) (Kinetic.instant (tick n (j+1))) z := by
  unfold Kinetic.along
  rw [← integral_neg]
  refine integral_mono_ae (m.neg.mono_set inter_subset_right)
    (k.mono_set inter_subset_right) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Ioc)] with t p
  rw [cost,ite_eq_left (show (travel z t).2.1 ∈ wide A Δ from localize h v q b p.1)]
  exact neg_le_abs _

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
