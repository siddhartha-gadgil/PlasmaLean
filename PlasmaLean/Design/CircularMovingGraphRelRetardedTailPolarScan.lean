/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarApex
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailProbe

/-! # Pairing the high momentum probes with cone traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {f : ℝ → Total} {K : Space → ℝ} {F : Space × ℝ → ℝ} {t B d A ε : ℝ}

def scan (A : ℝ) (f : ℝ → Total) (K : Space → ℝ) (t : ℝ) :=
  ∫ w : Ray, ∫ s in (0:ℝ)..t, probe A (f s) K ((t-s) • (w:Space)) ∂volume ∂sphereLaw

theorem shifted_probe (b : Space)
    (eq : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x : Space, mass A (f s) (x+b) = F (x,s))
    (w : Ray) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), probe A (f s) K ((t-s) • (w:Space)) =
      ∫ x : Space, |K (x+b)| * F (follow x t (w,s)) := by
  filter_upwards [eq] with s h
  let a := (t-s) • (w:Space)
  rw [probe,← integral_add_right_eq_self _ (a+b)]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae h] with y hy
  change mass A (f s) (y+a+b) = _ at hy
  rw [← add_assoc,hy]
  congr 3
  abel

theorem scan_eq (b : Space) (ht : 0 ≤ t) (ck : Integrable K)
    (m : Measurable F) (h : ∀ z, F z ∈ Icc 0 B)
    (eq : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x : Space, mass A (f s) (x+b) = F (x,s)) :
    scan A f K t = ∫ x : Space, |K (x+b)| * (∫ z, F (follow x t z) ∂coneTime t) := by
  let G := fun z : (Ray × ℝ) × Space => |K (z.2+b)| * F (follow z.2 t z.1)
  have ki : Integrable (fun y => |K (y+b)|) :=
    (measurePreserving_add_right volume b).integrable_comp_of_integrable ck.abs
  have i : Integrable G ((coneTime t).prod volume) := by
    have a : Measurable (fun z : (Ray × ℝ) × Space => F (follow z.2 t z.1)) :=
      m.comp (show Measurable (fun z : (Ray × ℝ) × Space => follow z.2 t z.1) by
        unfold follow; fun_prop)
    refine ((ki.mul_const B).comp_snd (coneTime t)).mono'
      ((ki.comp_snd (coneTime t)).aestronglyMeasurable.mul a.aestronglyMeasurable) ?_
    filter_upwards with z
    unfold G
    rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_of_nonneg (h _).1]
    exact mul_le_mul_of_nonneg_left (h _).2 (abs_nonneg _)
  have e := integral_integral_swap (f:=fun z x => |K (x+b)| * F (follow x t z)) i
  simp_rw [integral_const_mul] at e
  refine Eq.trans ?_ e
  rw [integral_prod _ i.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le ht]
  exact integral_congr_ae (shifted_probe b eq w)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
