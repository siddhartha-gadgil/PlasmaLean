/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRatios

/-! # The three physical densities and their moment conditions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {q Rₘ l P : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space}

structure Densities where
  D : Space → ℝ
  T : Space → ℝ
  E : Space → ℝ

def momentum (f : Space → ℝ) (x : Space) :=
  ∫ p, f p * ⟪x,p⟫

def flux (f : Space → ℝ) (m : ℝ) (x : Space) :=
  ∫ p, f p * ⟪x,Profile.speedVector m p⟫

def pressure (f : Space → ℝ) (m : ℝ) (x : Space) :=
  ∫ p, f p * (⟪x,p⟫ * ⟪x,Profile.speedVector m p⟫)

structure Exact (a : Mixture) (q N P : ℝ) (J : Space) (S : Space →ₗ[ℝ] Space)
    (f : Densities) : Prop where
  counts : (∫ p, f.D p) = N/2 ∧ (∫ p, f.T p) = N/2 ∧ (∫ p, f.E p) = N
  neutral : (∫ p, q * f.D p) + (∫ p, q * f.T p) + (∫ p, (-q) * f.E p) = 0
  rest : ∀ x, momentum f.D x + momentum f.T x + momentum f.E x = 0
  current : ∀ x, q * (flux f.D a.D.mass x + flux f.T a.T.mass x -
    flux f.E a.E.mass x) = ⟪J,x⟫
  stress : ∀ x, pressure f.D a.D.mass x + pressure f.T a.T.mass x +
    pressure f.E a.E.mass x = P * ‖x‖^2 + ⟪S x,x⟫

namespace Mixture

variable (a : Mixture)

def modulate (l N : ℝ) (aD aE : Space) (c : Slots → ℝ) (b : Slots → Space) : Densities where
  D := Layer.density a.D.packet (1/2) l N aD c b
  T := Layer.density a.T.packet (1/2) l N 0 c b
  E := Layer.density a.E.packet 1 l N aE c b

def number (l P : ℝ) (S : Space →ₗ[ℝ] Space) :=
  (a.moments l).count l (P + thirdTrace S)

def profile (q l P : ℝ) (J : Space) (S : Space →ₗ[ℝ] Space) :=
  let k := a.moments l
  a.modulate l (a.number l P S) (k.deuteron q l J)
    (k.electron q l J) (k.adjust weights l) (axes S)

theorem counts (hl : 0 < l) (N : ℝ) (aD aE : Space) (c : Slots → ℝ) (b : Slots → Space) :
    let f := a.modulate l N aD aE c b
    (∫ p, f.D p) = N/2 ∧ (∫ p, f.T p) = N/2 ∧ (∫ p, f.E p) = N := by
  let := a.D.prob
  let := a.T.prob
  let := a.E.prob
  simp only [modulate,density_count _ _ _ _ _ _ a.D.radial hl,
    density_count _ _ _ _ _ _ a.T.radial hl,density_count _ _ _ _ _ _ a.E.radial hl,
    a.D.norm,a.T.norm,a.E.norm]
  constructor
  · ring
  constructor <;> ring

end Mixture

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
