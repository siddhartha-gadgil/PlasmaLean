/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellSigned

/-! # Localization of the Maxwell vector tests in space and time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

open Vacuum

variable {P : Put} {X Y : Reader} {A : ℝ × Space → Space} {t : ℝ} {D : Set Space}
    {E B J : Spacetime → Space} {E₀ Eₜ : Space → Space}

/-- Only representatives on the cylinder, including both time faces, are fixed. -/
def Represents (t : ℝ) (D : Set Space) (X Y : Reader)
    (E B J : Spacetime → Space) (E₀ Eₜ : Space → Space) : Prop :=
  ∃ u g, IntegrableOn g (Ioc 0 t) ∧
    (∀ᵐ x, x ∈ D → E₀ x = X (u x)) ∧
    (∀ᵐ x, x ∈ D → Eₜ x = X (forced u g t x)) ∧
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x, x ∈ D →
      let z := WithLp.toLp 2 (s,x)
      E z = X (forced u g s x) ∧ B z = Y (forced u g s x) ∧ J z = -X (g s x)

theorem cylinder_eq (d : IsCompact D) {f : Spacetime → ℝ} (i : Integrable f (tube t D)) :
    (∫ x in sectionSet t D, f x) = ∫ s in Ioc 0 t, ∫ x in D, f (WithLp.toLp 2 (s,x)) := by
  have p := Plane.section_preserving t d.measurableSet
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv
  have y : MeasurePreserving e.symm
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict D)) (tube t D) :=
    MeasurePreserving.symm e p
  refine (y.integral_comp e.symm.measurableEmbedding f).symm.trans ?_
  exact integral_prod _ (y.integrable_comp_of_integrable i)

theorem action_off (k : IsCompact D) (s : ℝ)
    (a : ∀ x ∉ D, A (s,x) = 0 ∧ dt A (s,x) = 0) (x : Space) (h : x ∉ D) (v b j : Space) :
    action A s x v b j = 0 := by
  have e : (fun y => A (s,y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds h] with y hy
    exact (a y hy).1
  have z : fieldCurl (fun y => A (s,y)) x = 0 := by
    rw [fieldCurl,e.fderiv_eq,fderiv_const_apply]
    ext i
    fin_cases i <;> simp [curlOp]
  simp [action,z,(a x h).1,(a x h).2]

private theorem face_eq {u : MaxwellGroup.State} {U : Space → Space}
    (h : ∀ᵐ x, x ∈ D → U x = X (u x)) (a : ∀ x ∉ D, A (t,x) = 0) :
    (∫ x, ⟪U x,A (t,x)⟫) = ∫ x, ⟪X (u x),A (t,x)⟫ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases l : x ∈ D
  · rw [hx l]
  simp [a x l]

theorem Represents.transfer (r : Represents t D X Y E B J E₀ Eₜ)
    (h : Signed P X Y) (p : 0 ≤ t) (d : IsCompact D)
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (off : ∀ s ∈ Icc 0 t, ∀ x ∉ D, A (s,x) = 0 ∧ dt A (s,x) = 0)
    {f : Spacetime → ℝ} (i : Integrable f (tube t D))
    (eq : ∀ z, f z = action A z.fst z.snd (E z) (B z) (J z)) :
    (∫ x, ⟪Eₜ x,A (t,x)⟫) - (∫ x, ⟪E₀ x,A (0,x)⟫) = ∫ z in sectionSet t D, f z := by
  obtain ⟨u,g,l,b,y,q⟩ := r
  rw [face_eq y (fun x hx => (off t (right_mem_Icc.mpr p) x hx).1),
    face_eq b (fun x hx => (off 0 (left_mem_Icc.mpr p) x hx).1),
    h.integral p u l c k,cylinder_eq d i]
  apply integral_congr_ae
  filter_upwards [q,ae_restrict_mem measurableSet_Ioc] with s hs m
  refine (integral_restricted d.measurableSet (ae_of_all _ fun x hx =>
    action_off d s (off s (Ioc_subset_Icc_self m)) x hx _ _ _)).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem d.measurableSet,ae_restrict_of_ae hs] with x hx hx'
  obtain ⟨j₁,j₂,j₃⟩ := hx' hx
  rw [eq,j₁,j₂,j₃]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
