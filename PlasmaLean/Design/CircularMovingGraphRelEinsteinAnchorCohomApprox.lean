/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomAdjoint

/-! # Residual criterion for a finite adjoint predictor -/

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

variable {s A B L Z b γ σ : ℝ} {Q w : Newton.Angular}

def reference (b : ℝ) (c : ℂ) (w : Newton.Angular) : Newton.Angular :=
  fun z => c - ((b:ℂ)*dx w z + dt w z)

theorem reference_mean (p : Periodic w) (b : ℝ) (c : ℂ) :
    ctrace (reference b c w) ∧ mean (reference b c w) = c := by
  have u : ctrace (dx w) := p.derivative (1,0)
  have v : ctrace (dt w) := p.derivative (0,1)
  have bc : ctrace (fun z => (b:ℂ)*dx w z) := continuous_const.mul u
  refine ⟨continuous_const.sub (bc.add v),?_⟩
  unfold reference
  rw [sub_mean (f := fun _ => c) (g := fun z => (b:ℂ)*dx w z + dt w z)
    continuous_const (bc.add v),mean_const,
    mean_add (f := fun z => (b:ℂ)*dx w z) (g := dt w) bc v,mean_mul,p.mx,p.mt]
  ring

def Data.estimate (d : Data) (b : ℝ) (w : Newton.Angular) :=
  b + (mean (d.weighted b w)).re

def Data.error (d : Data) (b : ℝ) (Q w : Newton.Angular) (c : ℂ) : Newton.Angular :=
  fun z => (Q z - reference b c w z)*d.P b z

namespace Loss
variable (loss : Loss b γ σ) {d e : Data} (h : d.OnStrip b s A)
    (g : e.OnStrip b s B)
    (twist : ctrace Q) (room : σ < s) (a : StripFunction (s-σ) Z w)
include loss h twist room a

theorem approximate (c : ℂ) :
    d.predicted b Q = d.estimate b w + (mean (d.error b Q w c)).re ∧
    ctrace (d.error b Q w c) := by
  have v := loss.correction h.h room
  have ps := sub_pos.mpr room
  have pw := periodic a ps
  have cw : ctrace (dx w) := pw.derivative (1,0)
  have cd : ctrace (d.P b) := (periodic v.1 ps).derivative (1,0)
  have r := reference_mean pw b c
  have l := loss.step.trans room
  have eq : mean (fun z => reference b c w z * d.P b z) = mean (fun z => d.energy z * dx w z) := by
    refine adjoint (b := b) v.1 a ps (h.h.trace l) r.1
      (fun x y => (v.2.2 (x,y) (by simp [Newton.strip,ps])).1) ?_
    intro x y
    rw [r.2]
    unfold reference
    ring
  refine ⟨?_,(twist.sub r.1).mul cd⟩
  have er : mean (d.error b Q w c) = mean (fun z => Q z * d.P b z) -
      mean (fun z => d.energy z * dx w z) := by
    unfold Data.error
    simp only [sub_mul]
    rw [sub_mean (f := fun z => Q z * d.P b z) (g := fun z => reference b c w z * d.P b z)
      (twist.mul cd) (r.1.mul cd),eq]
  rw [er]
  unfold Data.predicted Data.drive Data.estimate Data.weighted
  rw [mean_add (h.v.trace l) (twist.mul cd),mean_add (h.v.trace l) ((h.h.trace l).mul cw)]
  simp only [Complex.add_re,Complex.sub_re]
  ring

include g

theorem estimate_error (c : ℂ) {r D : ℝ}
    (defect : ∀ x y : ℝ, ‖Q (x,y) - reference b c w (x,y)‖ ≤ r)
    (bd : ∀ z ∈ Newton.strip s, ‖e.energy z-d.energy z‖ ≤ D) :
    |(e.predicted b Q - d.predicted b Q) - (e.estimate b w - d.estimate b w)| ≤
      r * (constant γ σ * D) := by
  have v := loss.approximate h twist room a c
  have u := loss.approximate g twist room a c
  rw [u.1,v.1,show ∀ x y p q : ℝ, x+p-(y+q)-(x-y)=p-q by intros; ring,
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (Newton.mean_error u.2 v.2 ?_)
  intro x y
  have k := (loss.difference g.h h.h room bd (z := (x,y))
    (by simp [Newton.strip,sub_pos.mpr room])).2
  have d1 := (fderiv ℂ (solve b e.energy) (x,y) - fderiv ℂ (solve b d.energy) (x,y)).le_of_opNorm_le
    k ((1,0) : Newton.Angles)
  have pd : ‖e.P b (x,y) - d.P b (x,y)‖ ≤ constant γ σ * D := by
    simpa [Data.P,dx,Prod.norm_def] using d1
  unfold Data.error
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (defect x y) pd (norm_nonneg _) ((norm_nonneg _).trans (defect x y))

end Loss

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
