/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeLeaf

/-! # Endpoint and velocity identities for arbitrary child laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {M : S → Measure Code}

structure Family (D : Set Space) (y : SI.System W) (i : Fin 4) (δ : ℝ)
    (h : Space → ℝ) (g : Space → Space → ℝ) (M : S → Measure Code) : Prop where
  resolution : Windows.Resolution i δ S h g
  children : ∀ v : S, Basic D y i (g v) (M v)

def pooled (M : S → Measure Code) := ∑ v : S, M v

theorem Family.finite (r : Family D y i δ h g M) : IsFiniteMeasure (pooled M) := by
  let (v : S) := (r.children v).finite
  unfold pooled
  infer_instance

theorem Family.left (r : Family D y i δ h g M) :
    (pooled M).map Splice.left = Splice.starts D y i h + exchange D y i S g := by
  rw [pooled,← Measure.sum_fintype,Measure.map_sum left_meas.aemeasurable,Measure.sum_fintype]
  simp only [fun v => (r.children v).starts,Splice.starts,Finset.sum_add_distrib]
  rw [Finset.sum_coe_sort S (fun v => Clock.live D ((y.u i).moment (g v)) 0),
    Finset.sum_coe_sort S (fun v => Clock.packet D (Windows.transfer y i (g v)) 0 10),
    r.resolution.live,r.resolution.gains,add_assoc]

theorem Family.right (r : Family D y i δ h g M) :
    (pooled M).map Splice.right = Splice.ends D y i h + exchange D y i S g := by
  rw [pooled,← Measure.sum_fintype,Measure.map_sum right_meas.aemeasurable,Measure.sum_fintype]
  simp only [fun v => (r.children v).ends,Splice.ends,Finset.sum_add_distrib]
  rw [Finset.sum_coe_sort S (fun v => Clock.live D ((y.u i).moment (g v)) 10),
    Finset.sum_coe_sort S (fun v => Clock.packet D (-Windows.transfer y i (g v)) 0 10),
    r.resolution.live,r.resolution.losses,add_assoc]

theorem pooled_ae {R : Code → Prop} (k : ∀ v : S, ∀ᵐ u ∂M v, R u) : ∀ᵐ u ∂pooled M, R u := by
  rw [pooled,← Measure.sum_fintype,Measure.ae_sum_iff]
  exact k

theorem Family.child_around (r : Family D y i δ h g M) {ε : ℝ} (k : Around i h v ε)
    (a : S) : Around i (g a) v ε := by
  intro p hp
  apply k
  rw [← r.resolution.sum p]
  exact (Finset.sum_pos' (fun z hz => r.resolution.nonneg z hz p)
    ⟨a,a.property,(r.resolution.nonneg a a.property p).lt_of_ne hp.symm⟩).ne'

theorem Family.active (r : Family D y i δ h g M)
    (ht : t ∈ I) {A : Set Space} (m : MeasurableSet A) :
    pooled M (sight token t A) = Clock.stock D ((y.u i).moment h) t A := by
  rw [pooled,sum_apply]
  have b (v : S) : M v (sight token t A) = Clock.live D ((y.u i).moment (g v)) t ({t} ×ˢ A) := by
    rw [live_slice _ _ _ m]
    exact (r.children v).active t ht A m
  simp only [b]
  rw [Finset.sum_coe_sort S (fun v => Clock.live D ((y.u i).moment (g v)) t ({t} ×ˢ A)),
    ← sum_apply,r.resolution.live,live_slice _ _ _ m]

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
