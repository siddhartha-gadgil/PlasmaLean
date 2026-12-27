/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportKick

/-! # The observed streaming term on a translated test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace

open Average (V V_smooth)

variable {m q : Fin 6 → ℝ} {φ : Weight}

def Windowed (φ : Weight) (b : Space) (r : ℝ) : Prop :=
  ∀ i t x y, x ∉ ball b r → fderiv ℝ (φ i) (t,x,y) = 0

theorem windowed (k : ∀ i, HasCompactSupport (φ i)) (b : Space) :
    ∃ r : ℝ, 0 < r ∧ Windowed φ b r := by
  let X := ⋃ i, tsupport (fderiv ℝ (φ i))
  have e : IsCompact X := isCompact_iUnion (fun i => ((k i).fderiv ℝ).isCompact)
  obtain ⟨R,l⟩ := e.exists_bound_of_continuousOn
    (show Continuous (fun z : ℝ × Point => z.2.1-b) by fun_prop).continuousOn
  refine ⟨|R|+1,by positivity,fun i t x y h => image_eq_zero_of_notMem_tsupport ?_⟩
  intro p
  apply h
  rw [mem_ball,dist_eq_norm]
  exact (l _ (mem_iUnion_of_mem i p)).trans_lt ((le_abs_self R).trans_lt (lt_add_one _))

theorem translate_deriv (d : ∀ i, ContDiff ℝ 1 (φ i)) (a : Space)
    (i : Fin 6) (t : ℝ) (x y : Space) :
    fderiv ℝ (Sample.offsetTest a φ i) (t,x+a,y) = fderiv ℝ (φ i) (t,x,y) := by
  let z : ℝ × Point := (t,x+a,y)
  let u : ℝ × Point := (0,a,0)
  have e : Sample.offsetTest a φ i = φ i ∘ (fun w => w-u) := by
    ext w
    change φ i (w.1,w.2.1-a,w.2.2) = φ i (w.1-0,w.2.1-a,w.2.2-0)
    simp
  have l : z-u = (t,x,y) := by simp [u,z]
  have h := (((d i).differentiable one_ne_zero (z-u)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const u)).fderiv
  rw [e]
  simpa only [id_eq,l,ContinuousLinearMap.comp_id] using h

variable {S : ℝ} {p : 0 ≤ S} {k : MaxwellGroup.Kernel} {D : Field}
    {a b : Space} {r : ℝ} {u : History S} {Y : MaxwellGroup.State}

theorem at_point (d : ∀ i, ContDiff ℝ 1 (φ i))
    (t : ℝ) {x : Space} (eq : Y x = k.observe (extend p u t) (a+x))
    (m q : Fin 6 → ℝ) (D : Field) (y : Species.Momentum) :
    eval (stream m q (E k p u) (B k p D u) (Sample.offsetTest a φ)) t (x+a,y) =
    streaming m q φ t x (pair Y (fun x => D.val t (a+x)) x) y := by
  rw [eval,stream,translate_deriv d,streaming,kick_eq]
  simp only [pair,eq,add_comm x a]
  rfl

theorem pairing (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (l : ∀ i, HasCompactSupport (φ i))
    (h : Windowed φ b r) (t : ℝ) (f : Total)
    (eq : ∀ᵐ x, Y x = k.observe (extend p u t) (a+x)) (D : Field) :
    moment (stream m q (E k p u) (B k p D u) (Sample.offsetTest a φ)) t f =
      ∫ x in ball b r, evalAt (streaming m q φ t) f a (pair Y (fun x => D.val t (a+x))) x := by
  let j := stream m q (E k p u) (B k p D u) (Sample.offsetTest a φ)
  have e : Test j := stream_test m q _ _ (Sample.offset_smooth a d)
    (Sample.offset_test a (φ := φ) ⟨fun i => (d i).continuous,l⟩).supp pm
  obtain ⟨C,g⟩ := e.bound
  have i : Integrable (fun v => f v * eval j t v) Species.ν := by
    refine (L1.integrable_coeFn f).mul_bdd (e.eval_cont t).aestronglyMeasurable
      (ae_of_all _ fun v => ?_) (c := C)
    simpa only [Complex.norm_real] using g t v
  change moment j t f = _
  rw [moment,integral_prod _ i,← integral_add_right_eq_self
    (fun x => ∫ y, f (x,y) * eval j t (x,y) ∂Species.μ) a,
    ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [eq,(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
    (RelFiber.curry_ae ENNReal.one_ne_top f)] with x hx ex
  by_cases z : x ∈ ball b r
  · rw [indicator_of_mem z]
    apply integral_congr_ae
    filter_upwards [ex] with y e
    exact congrArg₂ (· * ·) e.symm (at_point d t hx m q D y)
  rw [indicator_of_notMem z]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change f (x+a,y) * eval j t (x+a,y) = 0
  rw [show eval j t (x+a,y) = _ from at_point d t hx m q D y,streaming,h _ t x _ z]
  simp

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
