/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortSeparation

/-! # A reversal forces two distinct momentum readings -/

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

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

namespace Detector

def bump {r : ℝ} (p : 0 < r) (y : Space) : ContDiffBump y :=
  ⟨r,2*r,p,by linarith⟩

def shutter {r : ℝ} (p : 0 < r) (y : Space) (s : Phase) := bump p y s.2.2

theorem plateaux {r : ℝ} (p : 0 < r) (h : Good A i z) {y : Space} {s : ℝ}
    (a : t ∈ I) (b : s ∈ I) (u : dist (particleMomentum z t) y < r)
    (v : 2*r < dist (particleMomentum z s) y) :
    separates (shutter p y) z t s := by
  have k : ContinuousOn (fun q => dist (particleMomentum z q) y) I :=
    continuous_dist.comp_continuousOn (h.cont.snd.snd.prodMk continuousOn_const)
  constructor
  · filter_upwards [(k t a).eventually (gt_mem_nhds u)] with q w
    exact (bump p y).one_of_mem_closedBall w.le
  filter_upwards [(k s b).eventually (lt_mem_nhds v)] with q w
  exact (bump p y).zero_of_le_dist w.le

end Detector

def Positioned (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ)
    (z : Kinetic.Book) : Prop :=
  ∀ t ∈ times A σ z, ∃ s ∈ block ξ i ×ˢ angularCell,
    Chart.mark X s = travel z t ∧ 0 < j.speed i σ s

theorem Formula.positioned (f : Formula j ξ i σ P) : ∀ᵐ z ∂P, Positioned j ξ i σ z := by
  have q := f.avoid (populated_meas j ξ i σ).compl
    (fun z a h => not_not.mpr ⟨z,⟨a,h⟩,rfl⟩)
  filter_upwards [q] with z h
  intro t m
  have u : travel z t ∈ populated j ξ i σ := by_contra (h t m)
  obtain ⟨s,⟨b,c⟩,e⟩ := u
  refine ⟨s,b,e,?_⟩
  by_contra! l
  change 0 < price j ξ i σ s at c
  rw [price,max_eq_right l,mul_zero] at c
  exact lt_irrefl _ c

theorem Screen.witness (o : Screen j ξ i δ) (p : 0 < ℓ) (k : |σ| = 1)
    (h : Good (Gross.region A ℓ) i z) (d : Detector.CausalPath z)
    (a : Positioned (j.scale p) ξ i σ z) (b : Positioned (j.scale p) ξ i (-σ) z)
    (e : SI.light * Δ ≤ ℓ * o.r)
    (m : t ∈ quick (Gross.region A ℓ) σ Δ z)
    (y : t ∉ small (j.scale p) ξ i σ δ z) :
    ∃ x ∈ o.points, t ∈ Detector.seen (Gross.region A ℓ) σ Δ
      (Detector.shutter o.pos x) z := by
  have f := (mem_quick.mp m).1
  obtain ⟨u,r,v,w,l⟩ := h.next_hit m
  obtain ⟨s,g,h₁,_⟩ := a t f
  obtain ⟨s',g',h₂,u₂⟩ := b u r
  have i₁ : δ < j.speed i σ s := by
    by_contra! c
    exact y (Finset.mem_filter.mpr ⟨f,s,⟨g,c⟩,h₁⟩)
  have i₂ : j.speed i σ s' ≤ 0 := by
    change 0 < - -σ * ⟪SI.speed i s'.1.2,j.N s'.2⟫ at u₂
    rw [Chart.speed]
    linarith
  have t₁ := (h.mem_times.mp f).1.1
  have t₂ := (h.mem_times.mp r).1.1
  have a₁ : ℓ • X s.2 = particlePosition z t := congrArg (fun z : Phase => z.2.1) h₁
  have a₂ : ℓ • X s'.2 = particlePosition z u := congrArg (fun z : Phase => z.2.1) h₂
  have q : dist (X s.2) (X s'.2) ≤ o.r := by
    have y := d t t₁ u t₂ v.le
    rw [← a₁,← a₂,dist_comm,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_of_nonneg p.le,← dist_eq_norm] at y
    exact le_of_mul_le_mul_left (y.trans ((mul_le_mul_of_nonneg_left
      (show u-t ≤ Δ by linarith) light_pos.le).trans e)) p
  obtain ⟨x,n,D,E⟩ := o.detect σ k s g s' g' i₁ i₂ q
  have m₁ : s.1.2 = particleMomentum z t := congrArg (fun z : Phase => z.2.2) h₁
  have m₂ : s'.1.2 = particleMomentum z u := congrArg (fun z : Phase => z.2.2) h₂
  rw [m₁] at D
  rw [m₂] at E
  exact ⟨x,n,Finset.mem_filter.mpr ⟨m,u,r,v,w,l,Detector.plateaux o.pos h t₁ t₂ D E⟩⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
