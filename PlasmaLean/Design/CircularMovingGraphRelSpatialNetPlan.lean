/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetRelative

/-! # Transport per initial electron on a whole measuring plan -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Net

theorem Signed.mono {D : Set Space} {J : ℝ → Space → Space} {a b : ℝ}
    (h : Signed D J a) (k : a ≤ b) : Signed D J b :=
  ⟨h.trace,fun p tr u hu v hv => (h.bound p tr u hu v hv).trans k⟩

theorem Export.mono {D : Set Space} {g : Signals} {a b c d : ℝ}
    (h : Export D g a b) (k : a ≤ c) (l : b ≤ d) : Export D g c d :=
  ⟨fun i => (h.species i).mono k,h.energy.mono l⟩

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {B : Set Space} {lo hi : ℝ}
    (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ)

/-- Uniform bounds normalized by the initial electron stock in each cut.
The two initial fuel populations are each half this number, and normalizing by
design inventory instead can only weaken the estimate. -/
def OnPlan (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (particles joules : ℝ) : Prop :=
  ∀ u ∈ Ioc (0:ℝ) 1,
    let g := r.input.state.signals
    let n := Cuts.mass (p.U u) (g.count .electron) 0
    0 < n ∧ n ≤ p.labels.cuts.geometry.count u ∧
    Cuts.mass (p.U u) (g.count .deuterium) 0 = n/2 ∧
    Cuts.mass (p.U u) (g.count .tritium) 0 = n/2 ∧
    Export (p.U u) g (particles*n) (joules*n)

theorem plan_bound {M E : ℝ} {bad : Set Space} {b : Fin 4 → ℝ}
    (pl : 0 < Λ) (pm : 0 ≤ M)
    (mw : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' W))
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad)
    (e : ∀ t ∈ I, ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W),
      ‖r.system.E t z‖ ≤ E)
    (k : ∀ i, 0 ≤ b i ∧ ∀ z ∈ closedBall (0:Space) L, ‖SI.kinetic i z‖ ≤ b i) :
    OnPlan p r (cost (core v.R v.z) M (particleCeiling C) / (SI.light*Λ))
      (cost (core v.R v.z) M (energyCeiling P C E b) / (SI.light*Λ)) := by
  intro u hu g n
  let t := p.labels.cuts
  have j := stock t hu (g:=g) (r.valid.locality.initial (p.U u))
  refine ⟨j.1,j.2.1,j.2.2.1,j.2.2.2,?_⟩
  have eq : n = occupiedCount t u := by
    have h := inventory t hu .electron (g:=g) (r.valid.locality.initial (p.U u) _)
    simpa only [launchShare,one_mul] using h
  rw [eq]
  have hi := Ioc_subset_Icc_self hu
  have h := absolute r pl mw w e k (t.reg u hi)
    ((t.sub_E hi).trans (subset_closure.trans p.labels.wall))
  exact ⟨fun i => relative pl pm (show 0 ≤ particleCeiling C from le_max_left 0 _) w t hu
    (fun _ ht => off_species r i ht) (h.species i),
    relative pl pm (show 0 ≤ energyCeiling P C E b from le_max_left 0 _) w t hu
      (fun _ ht => off_energy r ht) h.energy⟩

variable {r p}
theorem OnPlan.mono {a b c d : ℝ} (h : OnPlan p r a b) (k : a ≤ c) (l : b ≤ d) :
    OnPlan p r c d := by
  intro u hu
  obtain ⟨n,g,e,f,t⟩ := h u hu
  exact ⟨n,g,e,f,t.mono (mul_le_mul_of_nonneg_right k n.le) (mul_le_mul_of_nonneg_right l n.le)⟩

theorem OnPlan.design {a b : ℝ} (h : OnPlan p r a b) (ka : 0 ≤ a) (kb : 0 ≤ b)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    Export (p.U u) r.input.state.signals (a * p.labels.cuts.geometry.count u)
      (b * p.labels.cuts.geometry.count u) := by
  obtain ⟨_,g,_,_,t⟩ := h u hu
  exact t.mono (mul_le_mul_of_nonneg_left g ka) (mul_le_mul_of_nonneg_left g kb)

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
