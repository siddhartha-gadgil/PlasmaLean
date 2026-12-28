/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTwoProbes

/-! # Subtraction of the local Maxwell equations including both faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

variable {m q : Fin 6 → ℝ} {F : Fin 6 → XP → ℝ}
    {p : Retarded.Profile} {b : Symbol}

variable {X' Y' J' : Spacetime → Space} {ρ' : Spacetime → ℝ}
    {A' B' U' V' : Space → Space} {F' : Fin 6 → XP → ℝ} {χ : Space → ℝ}

theorem face_int (c : IsCompact D) (d : Compact t D φ) (e : Space) (a : IntegrableOn A D)
    {s : ℝ} (hs : s ∈ Icc 0 t) : Integrable (fun x => φ (s,x) * ⟪A x,e⟫) := by
  have h : Continuous (fun x => φ (s,x)) := d.smooth.continuous.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨M,m⟩ := c.exists_bound_of_continuousOn h.continuousOn
  rw [← integrableOn_univ,← Set.union_compl_self D]
  refine integrableOn_union.mpr ⟨(a.inner_const (𝕜:=ℝ) e).bdd_mul h.aestronglyMeasurable
    ((ae_restrict_mem c.measurableSet).mono m),?_⟩
  apply (integrable_zero _ ℝ _).congr
  filter_upwards [ae_restrict_mem c.measurableSet.compl] with x u
  rw [image_eq_zero_of_notMem_tsupport (d.support s hs x u),zero_mul]
  rfl

theorem face_sub (c : IsCompact D) (d : Compact t D φ) (e : Space) (a : IntegrableOn A D)
    (b : IntegrableOn A' D) {s : ℝ} (hs : s ∈ Icc 0 t) :
    face (A-A') e φ s = face A e φ s - face A' e φ s := by
  unfold face
  rw [← integral_sub (face_int c d e a hs) (face_int c d e b hs)]
  simp only [Pi.sub_apply,inner_sub_left,mul_sub]

theorem response_sub (φ : ℝ × Space → ℝ) (e : Space) (x : Spacetime) :
    response (X-X') (Y-Y') (J-J') e φ x =
      response X Y J e φ x - response X' Y' J' e φ x := by
  have h (u v : Space) : cross e (u-v) = cross e u - cross e v := map_sub (crossBilinear e) _ _
  simp only [response,Pi.sub_apply,inner_sub_left,h]
  rw [show ∀ a b : ℝ, ∀ u v : Space, (a-b,u-v) = (a,u)-(b,v) from fun _ _ _ _ => rfl,
    map_sub]
  ring

theorem Evolution.sub (c : IsCompact D) (p : 0 ≤ t)
    (a : IntegrableOn A D) (a' : IntegrableOn A' D)
    (u : IntegrableOn U D) (u' : IntegrableOn U' D)
    (x : Integrable X (tube t D)) (x' : Integrable X' (tube t D))
    (y : Integrable Y (tube t D)) (y' : Integrable Y' (tube t D))
    (j : Integrable J (tube t D)) (j' : Integrable J' (tube t D))
    (h : Evolution t D X Y J A U) (h' : Evolution t D X' Y' J' A' U') :
    Evolution t D (X-X') (Y-Y') (J-J') (A-A') (U-U') := by
  intro φ d e
  simp_rw [response_sub]
  rw [face_sub c d e u u' (right_mem_Icc.mpr p),face_sub c d e a a' (left_mem_Icc.mpr p),
    integral_sub (response_int c d.smooth e x y j) (response_int c d.smooth e x' y' j'),
    ← h φ d,← h' φ d]
  ring

theorem Gauss.sub (c : IsCompact D)
    (x : Integrable X (tube t D)) (x' : Integrable X' (tube t D))
    (r : Integrable ρ (tube t D)) (r' : Integrable ρ' (tube t D))
    (h : Gauss t D X ρ) (h' : Gauss t D X' ρ') : Gauss t D (X-X') (ρ-ρ') := by
  intro φ d
  have s (z : Spacetime) : gauss (X-X') (ρ-ρ') φ z = gauss X ρ φ z - gauss X' ρ' φ z := by
    simp only [gauss,Pi.sub_apply]
    rw [show ∀ u v : Space, ((0:ℝ),u-v) = (0,u)-(0,v) from
      fun u v => by simp, map_sub]
    ring
  simp_rw [s]
  rw [integral_sub (gauss_int c d.smooth x r) (gauss_int c d.smooth x' r'),h φ d,h' φ d,sub_zero]

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
