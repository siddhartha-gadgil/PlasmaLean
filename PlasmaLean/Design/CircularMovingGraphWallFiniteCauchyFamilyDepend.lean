/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyPass

/-! # Joint dependence on launch, position and time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Batch

theorem continuous [TopologicalSpace Ω] {F : Ω → Profile ι}
    (G : ∀ o, Limit.Family A (F o) T C) (a : Symmetric A ν)
    (cf : Continuous F) :
    ContinuousJets (fun o => (G o).solution) T := by
  intro o t p x i w hw
  rw [continuousAt_iff_ultrafilter]
  intro l hl
  have z : Tendsto id l.toFilter (𝓝 (o,t,x)) := tendsto_id.mono_left hl
  exact converge (F := fun q : Ω × ℝ × Space => F q.1) (fun q => G q.1)
    l a ((cf.tendsto o).comp z.fst_nhds) ((G o).solves a.toLocalized)
    i hw p tendsto_id z.snd_nhds.fst_nhds z.snd_nhds.snd_nhds

end Batch

/-- Local existence and uniqueness with continuous dependence in the
pointwise topology on the energy sublevel. All spatial derivatives through
order four are jointly continuous in the initial profile, time and point,
with a common bound and a common spacetime Lipschitz estimate. -/
theorem Advance.wellposed (e : Advance A (energy ν)) (a : Symmetric A ν) (R : ℝ) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∃ U : Sublevel ν R → ℝ → Profile ι,
      (∀ f, Solves A f.val T (U f) ∧ UniformJets (U f) T C) ∧ ContinuousJets U T := by
  obtain ⟨T,p,C,q,⟨g⟩⟩ := e.common a.toLocalized R
  exact ⟨T,p,C,q,fun f => (g f).solution,
    fun f => ⟨(g f).solves a.toLocalized,(g f).uniform⟩,
    Batch.continuous g a continuous_subtypeVal⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
