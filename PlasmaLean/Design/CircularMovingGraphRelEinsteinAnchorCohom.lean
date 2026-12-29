/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorBand

/-! # A centered cohomological correction at a fixed retained frequency -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {b s σ γ A B : ℝ} {f g : Newton.Angular}

structure Loss (b γ σ : ℝ) : Prop where
  pos : 0 < γ
  unit : γ ≤ 1
  good : b ∈ retained γ 3
  step : 0 < σ
  short : σ ≤ 1

def rhs (f : Newton.Angular) : Newton.Angular := fun z => -f z + mean f

def solve (b : ℝ) (f : Newton.Angular) := Newton.primitive b (rhs f)

def constant (γ σ : ℝ) : ℝ := 1769472 / γ / σ^6

def dx (f : Newton.Angular) : Newton.Angular := fun z => fderiv ℂ f z (1,0)
def dt (f : Newton.Angular) : Newton.Angular := fun z => fderiv ℂ f z (0,1)

theorem centered (h : StripFunction s A f) (ps : 0 < s) :
    StripFunction s (A+A) (rhs f) ∧ mean (rhs f) = 0 := by
  have neg : mean (fun z => -f z) = -mean f := by simpa using mean_mul (-1) f
  refine ⟨h.negative.plus (StripFunction.scalar (mean_bound ps h)),?_⟩
  unfold rhs
  rw [mean_add (h.negative.trace ps) continuous_const,neg,mean_const,neg_add_cancel]

namespace Loss
variable (d : Loss b γ σ)
include d

theorem positive : 0 < constant γ σ := by
  have := d.pos
  have := d.step
  unfold constant
  positivity

theorem correction (h : StripFunction s A f) (lt : σ < s) :
    StripFunction (s-σ) (constant γ σ*A) (solve b f) ∧
    (RealTrace f → RealTrace (solve b f)) ∧
    ∀ z ∈ Newton.strip (s-σ),
      dx (solve b f) z*b + dt (solve b f) z = -f z + mean f ∧
      ‖fderiv ℂ (solve b f) z‖ ≤ constant γ σ*A := by
  have ps := d.step.trans lt
  have nn : 0 ≤ A := (norm_nonneg _).trans (h.bound 0 (by simp [Newton.strip,ps]))
  obtain ⟨a,z⟩ := centered h ps
  obtain ⟨u,_,re,v⟩ := Newton.cohomology d.pos d.unit d.good
    (add_nonneg nn nn) a z d.step d.short lt
  have e : 884736*((A+A)/γ)/σ^6 = constant γ σ*A := by unfold constant; ring
  refine ⟨⟨u.hol,?_,u.pa,u.pu⟩,?_,?_⟩
  · intro w hw
    refine (u.bound w hw).trans ?_
    rw [← e]
    have p := d.pos
    have r := d.step
    field_simp
    linarith only [mul_le_mul_of_nonneg_left d.short nn,nn]
  · intro real
    apply re
    intro x y
    simp [rhs,real x y,mean_real real]
  intro w hw
  refine ⟨?_,(v w hw).2.trans_eq e⟩
  have eq := (v w hw).1
  rw [show ((b:ℂ),(1:ℂ)) = (b:ℂ) • ((1,0):Newton.Angles) + (0,1) by simp,
    map_add,map_smul,smul_eq_mul,mul_comm (b:ℂ)] at eq
  exact eq

theorem first_column (h : StripFunction s A f) (lt : σ < s) :
    StripFunction (s-σ) (constant γ σ*A) (dx (solve b f)) :=
  strip_partial (d.correction h lt).1 (fun z hz => ((d.correction h lt).2.2 z hz).2)

end Loss

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
