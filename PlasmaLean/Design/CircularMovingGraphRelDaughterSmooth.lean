/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterSample

/-! # Preservation of smoothness for signed product gains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

open Collision

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞}

/-- Substitution of a moving output and a family of incident weights into
the smooth coordinate change. -/
theorem sample_family {J : Space → Space × Space → ℝ}
    {B : Space → Space × Space → Space × Space}
    (sj : ContDiff ℝ ∞ (Function.uncurry J)) (sb : ContDiff ℝ ∞ (Function.uncurry B))
    {W : X → Space × Space → ℝ} (r : ContDiff ℝ n (Function.uncurry W))
    {y : X → Space} (s : ContDiff ℝ n y) :
    ContDiff ℝ n (Function.uncurry (fun x => fun z : Space × Space =>
      J z.2 (y x,z.1) * W x (B z.2 (y x,z.1)))) := by
  have e : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have l : ContDiff ℝ n (fun u : X × Space × Space => (u.2.2,y u.1,u.2.1)) :=
    contDiff_snd.snd.prodMk ((s.comp contDiff_fst).prodMk contDiff_snd.fst)
  exact ((sj.of_le e).comp l).mul
    (r.comp (contDiff_fst.prodMk ((sb.of_le e).comp l)))

/-- Smooth parameter families of compactly supported weights have smooth
laboratory marginals, including for signed data. -/
theorem smooth_family {W : X → Space × Space → ℝ}
    (r : ContDiff ℝ n (Function.uncurry W))
    (h : ∀ x, Function.support (W x) ⊆ incomingBox)
    {y : X → Space} (s : ContDiff ℝ n y) :
    ContDiff ℝ n (fun x => a.marginal (W x) (y x)) := by
  have t : ∀ x, Continuous (W x) := fun x =>
    r.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
  have e : (fun x => a.marginal (W x) (y x)) =
      fun x => ∫ z in samples, a.sample (W x) (y x) z ∂volume.prod angles :=
    funext fun x => a.sample_eq (t x) (h x) (y x)
  rw [e]
  exact ContDiff.parametric_integral (f := fun x => a.sample (W x) (y x)) samples_compact
    Subset.rfl samples_compact.measure_lt_top.ne
    (sample_family a.smooth_jac a.smooth_backward r s)

/-- Varying the multiplier and both phase densities gives a jointly regular
output in the parameters and laboratory momentum. -/
theorem smooth_source_family (c : ℝ)
    {q : X → ℝ} {f g : X → Space → ℝ} (mq : ContDiff ℝ n q)
    (mf : ContDiff ℝ n (Function.uncurry f)) (mg : ContDiff ℝ n (Function.uncurry g)) :
    ContDiff ℝ n (Function.uncurry (fun x => a.source c (q x) (f x) (g x))) := by
  let W := fun u : X × Space => pairDensity (scaledRate c (q u.1)) (f u.1) (g u.1)
  have e : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have t : ContDiff ℝ n (Function.uncurry W) :=
    ((mq.comp contDiff_fst.fst).mul (((accepted_smooth c).of_le e).comp contDiff_snd)).mul
      ((mf.comp (contDiff_fst.fst.prodMk contDiff_snd.fst)).mul
        (mg.comp (contDiff_fst.fst.prodMk contDiff_snd.snd)))
  exact a.smooth_family t (fun _ => pair_support _ _ _ _) contDiff_snd

/-- In particular each physical daughter inherits the common regularity
of smooth incident data at any fixed spacetime point. -/
theorem smooth_source (c q : ℝ) {f g : Space → ℝ} (mf : ContDiff ℝ n f)
    (mg : ContDiff ℝ n g) : ContDiff ℝ n (a.source c q f g) := by
  have e : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have r : ContDiff ℝ n (pairDensity (scaledRate c q) f g) :=
    (contDiff_const.mul ((accepted_smooth c).of_le e)).mul
      ((mf.comp contDiff_fst).mul (mg.comp contDiff_snd))
  exact a.smooth_family (W := fun _ : Space => pairDensity (scaledRate c q) f g)
    (r.comp contDiff_snd) (fun _ => pair_support _ _ _ _) contDiff_id

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
