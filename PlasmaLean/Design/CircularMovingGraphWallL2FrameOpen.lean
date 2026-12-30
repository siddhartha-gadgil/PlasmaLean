/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Independent

/-! # Openness of the two-field frame condition in physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

private theorem independent_open (ca : Continuous A) (cb : Continuous B)
    (h : ∀ q (a : Plane), a.1 • A q + a.2 • B q = 0 → a = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q ∈ angularCell, ∀ X Y : Space, ‖X - A q‖ < ε → ‖Y - B q‖ < ε →
      ∀ a : Plane, a.1 • X + a.2 • Y = 0 → a = 0 := by
  let S := angularCell ×ˢ sphere (0:Plane) 1
  let F (z : (Plane × Plane) × Space × Space) :=
    z.1.2.1 • (z.2.1 + A z.1.1) + z.1.2.2 • (z.2.2 + B z.1.1)
  have c : Continuous F := (continuous_fst.snd.fst.smul
    (continuous_snd.fst.add (ca.comp continuous_fst.fst))).add
    (continuous_fst.snd.snd.smul (continuous_snd.snd.add (cb.comp continuous_fst.fst)))
  have cp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  have e (q : Plane × Plane) (hq : q ∈ S) : F (q,0) ≠ 0 := by
    intro hz
    simp only [F,Prod.fst_zero,Prod.snd_zero,zero_add] at hz
    have k := mem_sphere_zero_iff_norm.mp hq.2
    rw [h _ _ hz,norm_zero] at k
    exact zero_ne_one k
  have u := compact_near cp (p := fun q x => F (q,x) ≠ 0)
    fun q hq => c.continuousAt.eventually_ne (e q hq)
  filter_upwards [u] with ε b q hq X Y x y a r
  by_contra na
  have t : ‖a‖⁻¹ • a ∈ sphere (0:Plane) 1 := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr na)])
  have nz := b (q,‖a‖⁻¹ • a) ⟨hq,t⟩ (X-A q,Y-B q) (by
    rw [Prod.norm_def]
    exact max_lt x y)
  apply nz
  change (‖a‖⁻¹ * a.1) • (X-A q + A q) + (‖a‖⁻¹ * a.2) • (Y-B q + B q) = 0
  rw [sub_add_cancel,sub_add_cancel,mul_smul,mul_smul,← smul_add,r,smul_zero]

theorem frame_open (i : CurvedFace) (p : 0 < l) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (X Y : Space → Space),
      Small ε (X ∘ movedPoint Ψ i - l • (i.X ∘ i.toTestFace.map)) →
      Small ε (Y ∘ movedPoint Ψ i - l • (i.Y ∘ i.toTestFace.map)) →
      ∀ q (a : Plane), a.1 • X (movedPoint Ψ i q) + a.2 • Y (movedPoint Ψ i q) = 0 → a = 0 := by
  have cx : Continuous (l • (i.X ∘ i.toTestFace.map)) := continuous_const.smul i.ax.continuous
  have cy : Continuous (l • (i.Y ∘ i.toTestFace.map)) := continuous_const.smul i.ay.continuous
  filter_upwards [independent_open cx cy (independent i p)] with ε d Ψ X Y x y q a
  obtain ⟨r,hr,eq⟩ := representative i q
  have t : movedPoint Ψ i r = movedPoint Ψ i q := congrArg Ψ eq
  rw [← t]
  exact d r hr _ _ (x r hr).1 (y r hr).1 a

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
