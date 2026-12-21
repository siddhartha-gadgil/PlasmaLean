/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermImmersion
public import PlasmaLean.Design.CircularGermPeriodic
public import PlasmaLean.Design.CircularGermGram

/-! # From an analytic immersion to a real and complex pressure seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open PlasmaLean.Circular.Construction.Flow
namespace ImmersedSeed
variable {K B : Map3} {ω : ℝ} (h : ImmersedSeed K B ω)

include h in
def realSurface : RealSurface (induced K B) ω := by
  have ab : AnalyticOnNhd ℝ B univ := h.gradient ▸ gradient_analytic h.ak h.af h.imm
  have period := surfaceGrad_periodic h.kx h.ku h.fx h.fu
  rw [h.gradient] at period
  obtain ⟨x,u⟩ := induced_periodic h.kx h.ku period.1 period.2
  obtain ⟨c,d⟩ := induced_pos (B := B) h.imm
  refine ⟨induced_analytic h.ak ab h.imm,x,u,c,d,h.pos,h.F,h.c,h.af,h.fx,h.fu,?_,h.flow⟩
  intro z
  rw [induced_energy _ (h.imm z),h.gradient]
  exact (real_inner_self_eq_norm_sq _).symm

include h in
theorem surface : Nonempty (Surface (induced K B) ω) :=
  h.realSurface.extend

end ImmersedSeed

end PlasmaLean.Circular.CoilControl.Newton
