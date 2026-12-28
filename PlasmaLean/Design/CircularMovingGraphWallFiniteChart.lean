/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteSum
public import PlasmaLean.Design.CircularMovingGraphWallFiniteLift

/-! # Actual finite motions fixing the conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

structure Chart (W : Set Space) (V : Space → Space) (Φ : Space ≃ₜ Space) : Prop where
  chart : ∀ x, Φ x = x + V x
  smooth : ContDiff ℝ 2 Φ
  backward : ContDiff ℝ 2 Φ.symm
  jac : ∀ x, (fderiv ℝ Φ x).det = pathJac V 1 x
  pos : ∀ x, 0 < pathJac V 1 x
  fixed : EqOn Φ id Wᶜ
  keep : Φ '' W = W

/-- Small common displacements are actual global diffeomorphisms.
The bound does not depend on the size of the vessel. -/
theorem charts :
    ∃ δ > (0:ℝ), ∀ {V : Space → Space} {h : ℝ} {W : Set Space}, h ≤ δ →
    ContDiff ℝ 2 V → Size V h → tsupport V ⊆ W → ∃ Φ, Chart W V Φ := by
  obtain ⟨κ,a,t⟩ := small_extension
  obtain ⟨L,p,k⟩ := distortion
  obtain ⟨s,r,w⟩ := exists_pos_mul_lt (show (0:ℝ) < 1 by norm_num) L
  refine ⟨min κ (min 1 s),lt_min a (lt_min one_pos r),?_⟩
  intro V h W b cv z d
  obtain ⟨bt,l,g⟩ := (show h ≤ κ ∧ h ≤ 1 ∧ h ≤ s by simpa [le_min_iff] using b)
  have v := cv.differentiable (by norm_num)
  obtain ⟨Φ,e⟩ := t univ V (by
    intro x _ y _
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun _ _ => v _)
      (fun x _ => (z x).2.trans bt) (mem_univ y) (mem_univ x))
  have eq : (⇑Φ) = id + V := funext fun x => e x (mem_univ x)
  have cf : ContDiff ℝ 2 Φ := eq.symm ▸ (contDiff_id.add cv : ContDiff ℝ 2 (id+V))
  have dj (x) : (fderiv ℝ Φ x).det = pathJac V 1 x := by
    rw [eq,fderiv_add (differentiableAt_id (𝕜:=ℝ)) (v x),fderiv_id,pathJac,one_smul]
  have j (x) : 0 < pathJac V 1 x := by
    have q := (k l (z x).2).2.2.2
    linarith only [(abs_le.mp q).1,mul_le_mul_of_nonneg_left g p,w]
  have ne (x) : (fderiv ℝ Φ x).det ≠ 0 := by rw [dj]; exact (j x).ne'
  let E := fun x => (LinearMap.equivOfDetNeZero (fderiv ℝ Φ x).toLinearMap
    (ne x)).toContinuousLinearEquiv
  have b : ContDiff ℝ 2 Φ.symm := Φ.contDiff_symm (f₀':=E)
    (fun x => (cf.differentiable (by norm_num) x).hasFDerivAt) cf
  have fix : EqOn Φ id Wᶜ := by
    intro x hx
    have zero : V x = 0 := by
      by_contra hx'
      exact hx (d (subset_closure hx'))
    rw [e x (mem_univ x),zero,add_zero]
    rfl
  refine ⟨Φ,fun x => e x (mem_univ _),cf,b,dj,j,fix,?_⟩
  have q : Φ '' Wᶜ = Wᶜ := by rw [fix.image_eq,image_id]
  exact compl_injective (by rw [← image_compl_eq Φ.bijective,q])

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
