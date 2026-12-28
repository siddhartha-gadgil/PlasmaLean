/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupLeast

/-! # Signed deviation from a compact radial reference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local

variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}


structure Benchmark (G : ℝ → Cell → Cell) (ρ A C L : ℝ)
    (Y : Pulse.Exterior.Profile) (V : ℝ → Cell) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (Y i)
  compact : ∀ i, HasCompactSupport (Y i)
  radial : Pulse.Exterior.Radial Y
  agrees : ∀ t ∈ Icc 0 A, ⇑(V t) =ᵐ[Species.μ] value Y t
  ode : ∀ t ∈ Ioo 0 A, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ*V t y
  box : ∀ t ∈ Icc 0 A, Box C (V t)
  cap : ∀ t ∈ Icc 0 A, confined L (V t)

structure Window (b : Space) (J : ℝ) (Y : Pulse.Exterior.Profile) (χ : Pulse.Weight) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (χ i)
  compact : ∀ i, HasCompactSupport (χ i)
  agrees : ∀ t x, x ∈ ball b J → Pulse.Exterior.Matches χ Y t x
  factor : ∃ ψ : Space → ℝ, ∀ i t x p, χ i (t,x,p) = ψ x * Y i (t,p)

theorem Benchmark.window (r : Benchmark G ρ A C L Y V) (b : Space) (J : ℝ) :
    ∃ χ, Window b J Y χ := by
  let B : ContDiffBump b := ⟨|J|+1,|J|+2,by positivity,by linarith⟩
  let χ : Pulse.Weight := fun i z => B z.2.1 * Y i (z.1,z.2.2)
  refine ⟨χ,fun i => (B.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
    ((r.smooth i).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))),
    ?_,?_,B,fun _ _ _ _ => rfl⟩
  · intro i
    let F := fun z : Space × ℝ × Space => (z.2.1,z.1,z.2.2)
    have cf : Continuous F := by unfold F; fun_prop
    apply HasCompactSupport.of_support_subset_isCompact
      ((B.hasCompactSupport.isCompact.prod (r.compact i).isCompact).image cf)
    intro z hz
    exact ⟨(z.2.1,z.1,z.2.2),⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩,rfl⟩
  intro t x hx i p
  have hb : x ∈ ball b B.rIn := ball_subset_ball
    ((le_abs_self J).trans (lt_add_one _).le) hx
  filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually
    (B.eventuallyEq_one_of_mem_ball hb)] with z e
  change B z.2.1 = 1 at e
  exact congrArg (fun a => a * Y i (z.1,z.2.2)) e |>.trans (one_mul _)

theorem Window.test (w : Window b J Y χ) : Pulse.Test χ :=
  ⟨fun i => (w.smooth i).continuous,w.compact⟩

theorem Window.deviation (w : Window b J Y χ)
    (r : Solves (Species.transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    (ht : t ∈ Ioo 0 T) :
    let d := w.test.density
    let j := (Pulse.stream_test m q D H w.smooth w.compact pm).density
    HasDerivAt (fun s => Species.transport m q pm D H 1 s 0 (f s-d s))
      (Species.transport m q pm D H 1 t 0
        (Pulse.residual a h δ f d j t+(multi h δ).generator 1 δ (f t - d t))) t := by
  intro d j
  have y := (Pulse.pull_path (Species.streaming m q pm D H)
    (Pulse.gain a h δ) r ht).sub (Pulse.comparator_path m q pm D H w.smooth w.compact t)
  have eq : a.gain h δ t (f t) - (ρ+δ⁻¹) • f t - j t =
      Pulse.residual a h δ f d j t + (multi h δ).generator 1 δ (f t - d t) := by
    rw [a.split,Pulse.residual,map_sub]
    abel
  simp only [Pi.sub_def,← map_sub] at y
  rw [eq] at y
  exact y

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
