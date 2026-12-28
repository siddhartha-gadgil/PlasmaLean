/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriodBody
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellSigned
public import PlasmaLean.Design.CircularMovingWeakDipole

/-! # Weak Ampère–Maxwell law for stationary spatial probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


/-- A fixed spatial test. The state may represent a field or the
electric injection of a particle current. Both use the same pairing. -/
def pairing (A : Space → Space) (u : MaxwellGroup.State) :=
  ∫ z, ⟪readE (u z),A z⟫

def curlPairing (A : Space → Space) (u : MaxwellGroup.State) :=
  ∫ z, ⟪readB (u z),fieldCurl A z⟫

variable {A : Space → Space} {u : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State} {t : ℝ}

private theorem graph (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) :
    ∃ v w : MaxwellGroup.State, Graph v w ∧
      (∀ u : MaxwellGroup.State, (inner ℂ u v).re = pairing A u) ∧
      (∀ u : MaxwellGroup.State, (inner ℂ u w).re = -curlPairing A u) := by
  let b := Kirchhoff.injection ∘ A
  have d : ContDiff ℝ 1 b := Kirchhoff.injection.contDiff.comp c
  have e : HasCompactSupport b := k.comp_left (map_zero Kirchhoff.injection)
  have m := d.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) e
  have a := MaxwellGroup.curl_reg d e
  have n : MemLp (curlFull b) 2 volume :=
    (((a 0).1.add (a 1).1).add (a 2).1).memLp_of_hasCompactSupport
      (((a 0).2.add (a 1).2).add (a 2).2)
  refine ⟨m.toLp _,n.toLp _,classical_graph d e m.coeFn_toLp n.coeFn_toLp,?_,?_⟩
  · intro u
    rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with z hz
    rw [hz]
    exact electric_sign.read _ _
  intro u
  rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner _ _),curlPairing,← integral_neg]
  apply integral_congr_ae
  filter_upwards [n.coeFn_toLp] with z hz
  rw [hz]
  exact electric_sign.curl _ A z (c.differentiable one_ne_zero z)

theorem pairing_integrable (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (u : MaxwellGroup.State) : Integrable (fun z => ⟪readE (u z),A z⟫) := by
  have m : MemLp (Kirchhoff.injection ∘ A) 2 volume :=
    (Kirchhoff.injection.contDiff.comp c).continuous.memLp_of_hasCompactSupport
      (k.comp_left (map_zero Kirchhoff.injection))
  refine (Complex.reCLM.integrable_comp (L2.integrable_inner u (m.toLp _))).congr ?_
  filter_upwards [m.coeFn_toLp] with z hz
  rw [hz]
  exact electric_sign.read _ _

theorem time_integrable (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (i : IntegrableOn J (Ioc 0 t)) :
    IntegrableOn (fun s => pairing A (J s)) (Ioc 0 t) := by
  obtain ⟨v,_,_,a,_⟩ := graph c k
  simp_rw [← a]
  exact Complex.reCLM.integrable_comp (Integrable.inner_const i v)

/-- The weak equation in light-speed-one coordinates, with the sign of
the six-species source chosen as in the actual Duhamel evolution. -/
theorem ampere (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (pt : 0 ≤ t) (i : IntegrableOn J (Ioc 0 t)) (u : MaxwellGroup.State) :
    pairing A (forced u (fun s => -J s) t) - pairing A u =
      ∫ s in Ioc 0 t, curlPairing A (forced u (fun s => -J s) s) - pairing A (J s) := by
  obtain ⟨v,w,g,a,b⟩ := graph c k
  have h : Moving (fun _ => v) (fun _ => 0) (fun _ => w) :=
    ⟨fun _ => hasDerivAt_const _ _,fun _ => g,continuous_const,continuous_const⟩
  have e := h.real_integrated u
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le pt).mpr i.neg)
  simp only [intervalIntegral.integral_of_le pt,zero_sub,Pi.neg_apply,inner_neg_right,
    inner_neg_left,Complex.add_re,Complex.neg_re] at e
  simp only [a,b,neg_neg,sub_eq_add_neg] at e
  simp only [sub_eq_add_neg]
  exact e

/-- A gradient has zero pairing with a compactly supported curl, even
if its scalar potential is only C¹ and does not have compact support. -/
theorem gradient_curl (c : ContDiff ℝ 2 A) (k : HasCompactSupport A)
    {u : Space → ℝ} (d : ContDiff ℝ 1 u) :
    (∫ z, fderiv ℝ u z (fieldCurl A z)) = 0 := by
  have cc : ContDiff ℝ 1 (fieldCurl A) := by
    have eq : fieldCurl A = curlCLM ∘ fderiv ℝ A := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [eq]
    exact curlCLM.contDiff.comp (c.fderiv_right (by norm_num))
  have kc : HasCompactSupport (fieldCurl A) := by
    refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  let Y := fun x => u x • fieldCurl A x
  have eq (z : Space) : fieldDiv Y z = fderiv ℝ u z (fieldCurl A z) := by
    unfold Y
    rw [fieldDiv_smul (d.differentiable one_ne_zero z) (cc.differentiable one_ne_zero z),
      CurvedFace.curl_solenoidal c,mul_zero,add_zero]
    rfl
  rw [← funext eq]
  exact integral_fieldDiv_eq_zero (Y := Y) (d.smul cc) (kc.smul_left (f := u))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
