/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpoint
public import PlasmaLean.Design.CircularMovingGraphRelColumnSolution
public import PlasmaLean.Design.CircularMovingGraphRelColumnExtractSupport

/-! # Full-time kinetic identity and field bound for the actual column solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L C D K M P Z : ℝ} {par : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {v₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {Y : Screen} {l r : Seed (charges e)}

theorem Solution.fields (a : Solution T e L C K d par angle H v₀ g Y)
    (i : Line.Incident H D) :
    ∀ᵐ z ∂Planar.slab T, ‖Line.electric H (Kinetic.current e L g) z‖ ≤ D+K ∧
      ‖Line.magnetic H (Kinetic.current e L g) z‖ ≤ D+K := by
  filter_upwards [a.identify,Line.slab_interior T] with z h t
  have j := a.controlled z.1 (Ioo_subset_Icc_self t) z.2
  rw [Prod.mk.eta,h,Prod.norm_def] at j
  obtain ⟨m,n⟩ := max_le_iff.mp j
  obtain ⟨f,g⟩ := Kinetic.incident_bound i z
  rw [(Line.split _ _ _).1,(Line.split _ _ _).2]
  exact ⟨(norm_add_le _ _).trans (add_le_add f m),(norm_add_le _ _).trans (add_le_add g n)⟩

/-- The same weak solution works on the whole production interval. -/
theorem Solution.endpoint (a : Solution T e L C K d par angle H v₀ g Y)
    (pt : 0 < T) (i : Line.Incident H D) (rate : Pulse.Sample.Singular L angle) :
    Kinetic.Tested T e L d par (fun i p => angle i ‖p‖)
      (Line.electric H (Kinetic.current e L g)) (Line.magnetic H (Kinetic.current e L g)) v₀ g :=
  kinetic_endpoint pt a.tested a.bounds (a.fields i) rate

theorem Solution.throughout (a : Solution T e L C K d par angle H v₀ g Y)
    (pt : 0 < T) (i : Line.Incident H D) (rate : Pulse.Sample.Singular L angle)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Kinetic.Tested t e L d par (fun i p => angle i ‖p‖)
      (Line.electric H (Kinetic.current e L g)) (Line.magnetic H (Kinetic.current e L g)) v₀ g := by
  rcases ht.1.eq_or_lt with e | l
  · subst t
    intro f _ φ a b _ _ h
    constructor <;> simp [Planar.slab,h]
  rcases ht.2.eq_or_lt with e | j
  · subst t
    exact a.endpoint pt i rate
  exact a.tested _ ⟨l,j⟩

theorem Realization.incident (a : Realization T e M P D Z L d par angle H l r) :
    Line.Incident H D := by
  obtain ⟨Hm,Hp,step⟩ := a.step
  refine ⟨?_,a.bd⟩
  rw [funext step]
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem Realization.endpoint (a : Realization T e M P D Z L d par angle H l r) :
    Kinetic.Tested T e L d par (fun i p => angle i ‖p‖)
      (Line.electric H (Kinetic.current e L (linePhase a.b a.g)))
      (Line.magnetic H (Kinetic.current e L (linePhase a.b a.g)))
      (lineLaunch l r Z) (linePhase a.b a.g) :=
  a.solution.endpoint a.pt a.incident a.sing

/-- The prelimit fields on the reachable ball and the physical momenta
obey the same bounds along the late sequence, with one unit of slack. -/
theorem Realization.late (a : Realization T e M P D Z L d par angle H l r) :
    let A := D+drivenEnvelope e M P D T par+1
    let i := a.z ∘ a.φ
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      (∀ x ∈ closedBall (0:Space) (a.R+T), ‖(E (a.k (i n)) a.pt.le (a.u (i n))).val t x‖ ≤ A ∧
        ‖(B (a.k (i n)) a.pt.le noField (a.u (i n))).val t x‖ ≤ A) ∧
      (∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 (P+‖charges e‖*A*t) → a.f (i n) t y = 0) := by
  intro K i
  have pr : 0 ≤ a.R := by linarith [a.space,a.span,a.pz,a.pt]
  exact late_support (k:=a.k ∘ i) (u:=a.u ∘ i) (f:=a.f ∘ i) (δ:=a.δ ∘ i)
    (h:=a.h ∘ i) (S:=a.t ∘ i) (fun n => a.run (i n)) a.start pr (fun n => a.pd (i n))
    (fun n => a.unit (i n)) (fun n => a.small (i n)) a.tangent a.bd a.wide
    (fun n => a.stop (i n)) (a.full.mono fun _ j => j.1) a.conv a.solution.controlled

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
