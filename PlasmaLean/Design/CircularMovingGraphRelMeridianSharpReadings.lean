/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpBudget
public import PlasmaLean.Design.CircularMovingGraphRelWindowScenarios

/-! # Joint readings at finite physical width and all prescribed sharp offsets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.PlanarResponse.Opening

open Rel.Kernel Spatial


open MeteredRun

variable {τ β c ε P₀ R₀ N Q D L C Λ tol ρ γ η width U h B : ℝ} {κ : ℝ≥0}
    {w : Device τ β} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F}
    {α : Fin 6 → ℝ}

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s rate w.W C Λ tol)

/-- The second tolerance has units of seconds. It controls absolute
throughput, including the time windows on the prescribed sharp cut.
The first tolerance bounds currents at fixed positive resolution. -/
structure Readings (width η γ : ℝ) : Prop where
  angular : Response r turn (η * |linkedSI w ε Λ|)
  finite : ∀ u ∈ Icc width (SI.light*20), Detector r 0 u (η * |linkedSI w ε Λ|) ∧
    ∀ φ ∈ Icc (0:ℝ) π, ∀ t ∈ Icc (0:ℝ) 10, meridionalRead r φ u t < η * |linkedSI w ε Λ|
  sharp : ∀ z ∈ Ioo (-SI.light) SI.light,
    Sections.Small (Sections.sectionCurrent r z) (γ * |linkedSI w ε Λ|) ∧
      SharpReading r z (γ * |linkedSI w ε Λ|) ∧
      Sections.Windows r z (γ * |linkedSI w ε Λ|)

variable {r}

theorem sharp_from_absolute {z M A G : ℝ}
    (law : Sections.Law r M z) (sh : SharpReading r z A)
    (cost : Sections.Small (Sections.sectionCurrent r z) G) : SharpReading r z G := by
  refine ⟨sh.initial,sh.flux,?_⟩
  intro t ht u hu tu
  obtain ⟨c,e,_⟩ := sh.transfer t ht u hu tu
  refine ⟨c,e,?_⟩
  rw [e,← law.primitive t ht u hu,intervalIntegral.integral_of_le tu,← Real.norm_eq_abs]
  have inc : Ioc t u ⊆ Ioc (0:ℝ) 10 := Ioc_subset_Ioc ht.1 hu.2
  apply (norm_integral_le_integral_norm _).trans_lt
  exact (setIntegral_mono_set law.integrable.1.norm
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => @inc _)).trans_lt cost.size

/-- The perturbation tolerance and the scale threshold work independently
of the offset, observation window and actual metered trajectory. -/
theorem GlobalSlabs.readings (g : GlobalSlabs κ ρ B) (sh : PolarShape κ ρ w.v w.H)
    (pr : 0 < ρ) (pg : 0 < γ) (a : Sections.chargeThreshold ρ ε γ B < w.l)
    (m : ∀ᶠ Λ in atTop, w.MeasuredAt h ρ U ε η width Λ)
    (law : ∀ᶠ Λ in atTop, Sections.Currents w κ ρ ε Λ)
    (ready : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α) :
    ∃ δ > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ δ → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol, Readings r width η γ := by
  obtain ⟨δ,p,slabs⟩ := g w sh ready
  refine ⟨δ,p,?_⟩
  filter_upwards [m,law,slabs,eventually_gt_atTop (0:ℝ)] with Λ k l b pl tol pt C r
  have sg := (SheetRun.cube_rates ready.power rfl L).2.2
  have q := (l sg r).1
  refine ⟨(k.angular sg r).1,fun u hu => (k.centered u hu).2 sg r,?_⟩
  intro z hz
  have small := q.small_budget ready.pe pl sh.1 pr pg a (b tol pt C r) hz
  have sharp := sharp_from_absolute (q.law hz) ((k.sharp sg r).2 z hz) small
  exact ⟨small,sharp,Sections.windows q hz sharp⟩

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
